// Independent oracle for the statement's Ragequit clauses (PPStatement @ tag statement-v1 = 961cd6e: Basic.lean, Tree.lean `climb`, Properties.lean R1-R3),
// computed with circomlibjs Poseidon, not with any circuit. For each input record (the circuit's input.json, decimal strings):
//   leaf        = h3 owner (h1 privateNullifyingKey) (h2 0 privateRevocableKey)                     keystoreLeaf, nullifyingKeyHash, authDigest
//   path        = for i < depth (i < 18): step (siblings[i], isLeft = bit i of keystoreLeafIndex == 0)   PP.Main.pathOf
//   climb       : x -> h2 (isLeft ? (x, sibling) : (sibling, x)) along the path
//   commitment  = h2 (h4 (h2 owner noteSecret) tokenId value metadata) label                          noteCommitment
//   nullifier   = h2 privateNullifyingKey commitment                                                  nullifierHash
// usage: DEPS_DIR=... node match-statement-oracle-ragequit.mjs   (stdin: JSON list of input records; stdout: JSON list of {root, commitment, nullifier})
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const { buildPoseidon } = require("circomlibjs");
const P = await buildPoseidon();
const h = (a) => P.F.toObject(P(a.map(BigInt)));
const items = JSON.parse(fs.readFileSync(0, "utf8"));
console.log(JSON.stringify(items.map((x) => {
  let cur = h([x.ownerAddress, h([x.privateNullifyingKey]), h([0n, BigInt(x.privateRevocableKey)])]);
  const depth = BigInt(x.keystoreTreeDepth), idx = BigInt(x.keystoreLeafIndex);
  for (let i = 0; i < x.keystoreSiblings.length; i++) {
    if (BigInt(i) < depth) { const isLeft = ((idx >> BigInt(i)) & 1n) === 0n; const s = BigInt(x.keystoreSiblings[i]); cur = isLeft ? h([cur, s]) : h([s, cur]); }
  }
  const commitment = h([h([h([x.ownerAddress, x.noteSecret]), x.tokenId, x.value, x.metadata]), x.label]);
  return { root: cur.toString(), commitment: commitment.toString(), nullifier: h([x.privateNullifyingKey, commitment]).toString() };
})));
