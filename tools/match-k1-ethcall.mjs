// Statement assumption K1, real EVM: read-only eth_call (no transaction) to the LIVE Ethereum verifiers of deposit, ragequit and transact_1x1.
// Valid proofs (made with the deployed proving keys from deployed-circuit witnesses: match/work/m5-deployed-*, step4-transact_1x1) are sent
//   1. unchanged                         -> must return true  (control: the call, the ABI and the proof are right)
//   2. with public signal i replaced by s_i + r (same residue mod r, >= r, < 2^256), for i = 0 and the last position -> must return false
//   3. with public signal i replaced by r (exactly)                                                                  -> must return false
// usage: DEPS_DIR=... node match-k1-ethcall.mjs <k1 dir with <c>-proof.json, <c>-public.json> <m3-summary.json (from the same-day M3 re-read)>
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const { createPublicClient, http, encodeFunctionData, decodeFunctionResult, parseAbi } = require("viem");
const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const [k1, summaryPath] = process.argv.slice(2);
const eth = JSON.parse(fs.readFileSync(summaryPath, "utf8")).find((x) => x.chain === "ethereum");
const client = createPublicClient({ transport: http(eth.rpc) });
console.log(`ethereum rpc ${eth.rpc}, block ${await client.getBlockNumber()}; eth_call only`);
let allOk = true;
for (const c of ["deposit", "ragequit", "transact_1x1"]) {
  const addr = eth.verifiers[c].address;
  const proof = JSON.parse(fs.readFileSync(`${k1}/${c}-proof.json`, "utf8")), pub = JSON.parse(fs.readFileSync(`${k1}/${c}-public.json`, "utf8")).map(BigInt);
  const n = pub.length;
  const abi = parseAbi([`function verifyProof(uint256[2] _pA, uint256[2][2] _pB, uint256[2] _pC, uint256[${n}] _pubSignals) view returns (bool)`]);
  const pA = [proof.pi_a[0], proof.pi_a[1]].map(BigInt), pC = [proof.pi_c[0], proof.pi_c[1]].map(BigInt);
  const pB = [[proof.pi_b[0][1], proof.pi_b[0][0]], [proof.pi_b[1][1], proof.pi_b[1][0]]].map((r) => r.map(BigInt));
  const call = async (sig) => {
    const data = encodeFunctionData({ abi, functionName: "verifyProof", args: [pA, pB, pC, sig] });
    try { const r = await client.call({ to: addr, data }); return decodeFunctionResult({ abi, functionName: "verifyProof", data: r.data }); }
    catch (e) { return "REVERT/ERROR: " + String(e.shortMessage ?? e.message).slice(0, 80); }
  };
  const base = await call(pub);
  const out = [`${c} (${addr}, ${n} public signals): unchanged valid proof -> ${base}`];
  let ok = base === true;
  for (const [label, mk] of [["signal 0 + r", (s) => { s[0] += R; }], [`signal ${n - 1} + r`, (s) => { s[n - 1] += R; }], ["signal 0 = r", (s) => { s[0] = R; }], [`signal ${n - 1} = r`, (s) => { s[n - 1] = R; }]]) {
    const s = pub.slice(); mk(s); const r = await call(s); out.push(`  ${label} (>= r, same residue for "+ r") -> ${r}`); ok &&= r === false;
  }
  console.log(out.join("\n")); allOk &&= ok;
}
console.log(allOk ? "LIVE VERIFIERS: valid proof true; every signal >= r returns false" : "UNEXPECTED RESULT: see above");
