// M3 (read-only): which verifier contracts do the live Privacy Pools v2 pools use, and are their
// key constants the 27 pinned groth16_vkey.json?  Only eth_chainId, eth_blockNumber, eth_getCode,
// eth_getStorageAt and eth_call are sent. No transaction, no signing.
//
// usage: DEPS_DIR=<dir with node_modules> node match-m3-onchain.mjs <circuits build dir> <out dir> [chainId ...]
//   <circuits build dir> = upstream/privacy-pools-v2-monorepo/packages/circuits/build
//   <out dir>            = where <chain>-<name>.hex and the JSON summary are written
// Pool address and RPC list: web app production config (0xbow-io/privacy-pools-v2 tag v1.7.0,
// config/prod-deployments.ts); the pool is the same address on every chain.
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const { createPublicClient, http, keccak256, encodeAbiParameters, parseAbi, decodeAbiParameters } = require("viem");
const build = process.argv[2];
const out = process.argv[3];
const only = process.argv.slice(4).map(Number);
fs.mkdirSync(out, { recursive: true });

const POOL = "0x0Eb42804BF897662aF851370eaeAdcDBEC1b97ed";
const CHAINS = [
  { id: 1, name: "ethereum", rpc: ["https://ethereum-rpc.publicnode.com"] },
  { id: 4114, name: "citrea", rpc: ["https://rpc.mainnet.citrea.xyz"] },
  { id: 56, name: "bnb", rpc: ["https://bsc-dataseed.binance.org", "https://bsc-rpc.publicnode.com"] },
  { id: 10, name: "optimism", rpc: ["https://optimism-rpc.publicnode.com"] },
  { id: 8453, name: "base", rpc: ["https://mainnet.base.org", "https://base-rpc.publicnode.com"] },
  { id: 42161, name: "arbitrum", rpc: ["https://arb1.arbitrum.io/rpc", "https://arbitrum-one-rpc.publicnode.com"] },
  { id: 4663, name: "robinhood", rpc: ["https://rpc.mainnet.chain.robinhood.com"] },
];
const ERC1967_IMPL = "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc";
const abi = parseAbi([
  "function depositVerifier() view returns (address)",
  "function ragequitVerifier() view returns (address)",
  "function verifiers(bytes32) view returns ((address addr, bytes4 selector))",
]);

// Circuit names and their pinned vkeys.
const names = ["deposit", "ragequit"];
for (let n = 1; n <= 5; n++) for (let m = 1; m <= 5; m++) names.push(`transact_${n}x${m}`);
const vkeys = {};
for (const c of names) {
  const vk = JSON.parse(fs.readFileSync(`${build}/${c}/groth16_vkey.json`));
  const want = []; const add = (n, v) => want.push([n, String(v)]);
  add("alpha.x", vk.vk_alpha_1[0]); add("alpha.y", vk.vk_alpha_1[1]);
  for (const [n, k] of [["beta", "vk_beta_2"], ["gamma", "vk_gamma_2"], ["delta", "vk_delta_2"]])
    for (const i of [0, 1]) for (const j of [0, 1]) add(`${n}[${i}][${j}]`, vk[k][i][j]);
  vk.IC.forEach((p, i) => { add(`IC${i}.x`, p[0]); add(`IC${i}.y`, p[1]); });
  vkeys[c] = { want, nIC: vk.IC.length };
}

function pushImmediates(hex) {
  const b = Buffer.from(hex, "hex"); const imm = new Set();
  for (let i = 0; i < b.length;) {
    const op = b[i];
    if (op >= 0x60 && op <= 0x7f) { const n = op - 0x5f; imm.add(BigInt("0x" + b.subarray(i + 1, i + 1 + n).toString("hex")).toString()); i += 1 + n; } else i++;
  }
  return imm;
}

const summary = [];
for (const ch of CHAINS) {
  if (only.length && !only.includes(ch.id)) continue;
  let client, rpcUsed, lastErr;
  for (const rpc of ch.rpc) {
    try {
      const c = createPublicClient({ transport: http(rpc, { retryCount: 2, timeout: 30000 }) });
      const cid = await c.getChainId();
      if (cid !== ch.id) { lastErr = `chainId ${cid} != ${ch.id} at ${rpc}`; continue; }
      client = c; rpcUsed = rpc; break;
    } catch (e) { lastErr = `${rpc}: ${e.shortMessage || e.message}`; }
  }
  const rec = { chain: ch.name, chainId: ch.id };
  summary.push(rec);
  if (!client) { rec.error = lastErr; console.log(`\n## ${ch.name} (${ch.id}): NO RPC ANSWERED: ${lastErr}`); continue; }
  rec.rpc = rpcUsed; rec.block = String(await client.getBlockNumber());
  console.log(`\n## ${ch.name} (${ch.id}) rpc ${rpcUsed} block ${rec.block}`);
  const poolCode = await client.getCode({ address: POOL });
  rec.poolCodeBytes = poolCode ? (poolCode.length - 2) / 2 : 0;
  console.log(`pool ${POOL} code bytes ${rec.poolCodeBytes}`);
  if (!rec.poolCodeBytes) { rec.error = "no code at pool address"; continue; }
  const implWord = await client.getStorageAt({ address: POOL, slot: ERC1967_IMPL });
  rec.erc1967Impl = implWord ? "0x" + implWord.slice(-40) : null;
  console.log(`ERC-1967 implementation slot: ${rec.erc1967Impl}`);
  if (rec.erc1967Impl && !/^0x0+$/.test(rec.erc1967Impl)) {
    const ic = await client.getCode({ address: rec.erc1967Impl });
    rec.implCodeBytes = ic ? (ic.length - 2) / 2 : 0;
    rec.implCodeKeccak = ic ? keccak256(ic) : null;
    console.log(`implementation code bytes ${rec.implCodeBytes} keccak ${rec.implCodeKeccak}`);
  }

  // verifier addresses
  const addrs = {}; // circuit name -> {addr, selector}
  addrs.deposit = { addr: await client.readContract({ address: POOL, abi, functionName: "depositVerifier" }) };
  addrs.ragequit = { addr: await client.readContract({ address: POOL, abi, functionName: "ragequitVerifier" }) };
  for (let n = 1; n <= 5; n++) for (let m = 1; m <= 5; m++) {
    const key = keccak256(encodeAbiParameters([{ type: "uint256" }, { type: "uint256" }], [BigInt(n), BigInt(m)]));
    const v = await client.readContract({ address: POOL, abi, functionName: "verifiers", args: [key] });
    addrs[`transact_${n}x${m}`] = { addr: v.addr, selector: v.selector };
  }
  rec.verifiers = {};
  const codeCache = {};
  for (const [c, a] of Object.entries(addrs)) {
    const r = { address: a.addr, selector: a.selector };
    rec.verifiers[c] = r;
    if (/^0x0+$/.test(a.addr)) { r.error = "zero address"; console.log(`${c}: ZERO ADDRESS`); continue; }
    if (!codeCache[a.addr]) {
      const code = (await client.getCode({ address: a.addr }) || "0x").slice(2);
      codeCache[a.addr] = { code, imm: pushImmediates(code), keccak: code ? keccak256("0x" + code) : null };
      fs.writeFileSync(`${out}/${ch.name}-${c}-${a.addr}.hex`, code);
    }
    const cc = codeCache[a.addr];
    r.codeBytes = cc.code.length / 2; r.codeKeccak = cc.keccak;
    // which pinned vkey(s) have all constants in this code?
    const full = [];
    let bestName = null, bestCnt = -1;
    for (const k of names) {
      const cnt = vkeys[k].want.filter(([, v]) => cc.imm.has(v)).length;
      if (cnt === vkeys[k].want.length) full.push(k);
      if (cnt > bestCnt) { bestCnt = cnt; bestName = k; }
    }
    r.fullMatch = full; r.bestPartial = full.length ? null : { circuit: bestName, found: bestCnt, of: vkeys[bestName].want.length };
    const expected = c;
    r.expectedCircuit = expected;
    r.ok = full.length === 1 && full[0] === expected;
    console.log(`${c}: ${a.addr} sel ${a.selector ?? "-"} code ${r.codeBytes} B keccak ${cc.keccak?.slice(0, 18)}…  constants of pinned vkey: ${full.length ? full.join(",") : "NONE (best " + bestName + " " + bestCnt + "/" + vkeys[bestName].want.length + ")"}  ${r.ok ? "OK" : "MISMATCH"}`);
  }
  const bad = Object.entries(rec.verifiers).filter(([, r]) => !r.ok).map(([c]) => c);
  rec.allOk = bad.length === 0;
  console.log(`${ch.name}: ${27 - bad.length}/27 verifiers carry exactly the pinned key of their circuit${bad.length ? "; NOT OK: " + bad.join(",") : ""}`);
}
fs.writeFileSync(`${out}/m3-summary.json`, JSON.stringify(summary, null, 1));
