// M2: is the ceremony beacon the RANDAO reveal of beacon slot S (CEREMONY.md)? Read-only execution-layer queries.
// Block B at slot S has header.mixHash = prevrandao = the RANDAO mix BEFORE B's own reveal; the next slot's block has
// prevrandao(S+1) = prevrandao(S) XOR sha256(randao_reveal(S))   (also across an epoch boundary, where the mix is copied).
// So: sha256(beaconHash) must equal prevrandao(S+1) XOR prevrandao(S), when blocks exist at both slots.
// usage: DEPS_DIR=... node match-m2-randao.mjs <beaconHash 0x..> <slot> [rpc]
import { createRequire } from "module";
import { createHash } from "crypto";
const require = createRequire(process.env.DEPS_DIR + "/");
const { createPublicClient, http } = require("viem");
const [beacon, slotS, rpc] = [process.argv[2], BigInt(process.argv[3]), process.argv[4] || "https://ethereum-rpc.publicnode.com"];
const c = createPublicClient({ transport: http(rpc, { timeout: 30000, retryCount: 3 }) });
const GENESIS = 1606824023n; // beacon chain genesis time (mainnet)
async function blockAtTime(ts) { // binary search the execution block with timestamp == ts
  let lo = 1n, hi = await c.getBlockNumber();
  while (lo < hi) { const mid = (lo + hi) / 2n; const b = await c.getBlock({ blockNumber: mid }); if (b.timestamp < ts) lo = mid + 1n; else hi = mid; }
  const b = await c.getBlock({ blockNumber: lo }); return b.timestamp === ts ? b : null;
}
const out = [];
for (let s = slotS; out.length < 2 && s < slotS + 8n; s++) { // a missed slot has no block and no reveal: use the next slot with a block
  const ts = GENESIS + 12n * s; const b = await blockAtTime(ts);
  if (!b) { console.log(`slot ${s} (timestamp ${ts}): no execution block (missed slot)`); continue; }
  console.log(`slot ${s} timestamp ${ts}: block ${b.number} hash ${b.hash} mixHash(prevrandao) ${b.mixHash}`); out.push(BigInt(b.mixHash));
}
if (out.length < 2) { console.log("no second block within 8 slots"); process.exit(2); }
const x = (out[0] ^ out[1]).toString(16).padStart(64, "0");
const h = createHash("sha256").update(Buffer.from(beacon.slice(2), "hex")).digest("hex");
console.log("prevrandao(S) xor prevrandao(S+1) =", "0x" + x); console.log("sha256(beaconHash)               =", "0x" + h);
console.log(x === h ? "MATCH: the beacon value is the RANDAO reveal of slot " + slotS : "NO MATCH");
