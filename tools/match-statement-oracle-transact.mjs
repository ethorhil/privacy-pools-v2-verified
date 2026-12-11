// Independent oracle and scenario builder for the Transact mutants, against the statement @ tag statement-v1 = 961cd6e:
// Basic.lean (noteAddressHash, noteCommitment, commitmentLeaf with COMMITMENT_LEAF_TAG, labelHash, nullifierHash, keystoreLeaf, authDigest),
// Tree.lean `climb`, `PP.Main.pathOf` (steps (siblings[i], isLeft = bit i of the leaf index == 0) for i < depth), Properties.lean T1-T8.
// Computed with circomlibjs Poseidon, not with any circuit.
//   node match-statement-oracle-transact.mjs oracle   (stdin: JSON list of input records; stdout: list of expected values)
//   node match-statement-oracle-transact.mjs scen <in.json> <outdir>   (writes the scenario inputs; see below)
// The dummy-free base scenario `base`: every spent note is a copy of note 0 (same secret, value, label, timestamp, path), so that one state
// root fits all of them even when a mutant changes the leaf hash; outputs: out0 takes all the value, the others 0, same label, amountOut 0.
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const { buildPoseidon } = require("circomlibjs");
const PO = await buildPoseidon();
const h = (a) => PO.F.toObject(PO(a.map(BigInt)));
const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const TAG = 3791694183000795315792098099581407680958131641292811872617553086713867485913n;
const climb = (x, sibs, idx, depth) => {
  let cur = BigInt(x); const ix = BigInt(idx), d = BigInt(depth);
  for (let i = 0; i < sibs.length; i++) if (BigInt(i) < d) { const left = ((ix >> BigInt(i)) & 1n) === 0n; const s = BigInt(sibs[i]); cur = left ? h([cur, s]) : h([s, cur]); }
  return cur;
};
const inCommit = (x, i, value) => h([h([h([x.ownerAddress, x.noteSecret[i]]), x.tokenId, value ?? x.value[i], 0n]), x.label[i]]);
const sleaf = (x, i, tagged = true, value) => { const c = inCommit(x, i, value); return tagged ? h([TAG, c, x.timestamp[i]]) : h([c, x.timestamp[i]]); };
const oracle = (x) => {
  const n = x.value.length, m = x.outputValue.length;
  const t1 = climb(h([x.ownerAddress, h([x.privateNullifyingKey]), h([0n, BigInt(x.privateRevocableKey)])]), x.keystoreSiblings, x.keystoreLeafIndex, x.keystoreTreeDepth);
  const t2 = [], t3 = [], t4 = [];
  for (let i = 0; i < n; i++) {
    t2.push(climb(sleaf(x, i), x.stateSiblings[i], x.stateLeafIndex[i], x.stateTreeDepth[i]).toString());
    t3.push(climb(h([x.label[i]]), x.associationSetSiblings[i], x.associationSetLeafIndex[i], x.associationSetTreeDepth[i]).toString());
    t4.push(h([x.privateNullifyingKey, inCommit(x, i)]).toString());
  }
  const t8 = [];
  for (let j = 0; j < m; j++) t8.push(h([h([x.outputNoteAddressHash[j], x.tokenId, x.outputValue[j], 0n]), x.outputLabel[j]]).toString());
  return { t1: t1.toString(), t2, t3, t4, t8 };
};
const mode = process.argv[2];
if (mode === 'oracle') {
  console.log(JSON.stringify(JSON.parse(fs.readFileSync(0, 'utf8')).map(oracle)));
} else if (mode === 'scen') {
  const x0 = JSON.parse(fs.readFileSync(process.argv[3], 'utf8')); const out = process.argv[4]; fs.mkdirSync(out, { recursive: true });
  const n = x0.value.length, m = x0.outputValue.length;
  const dup = (x, f) => { const y = JSON.parse(JSON.stringify(x)); for (const k of ['noteSecret', 'value', 'label', 'stateLeafIndex', 'stateSiblings', 'stateTreeDepth', 'associationSetLeafIndex', 'associationSetSiblings', 'associationSetTreeDepth', 'timestamp']) for (let i = 1; i < n; i++) y[k][i] = JSON.parse(JSON.stringify(y[k][0])); return y; };
  const setOut = (y, vals, labels) => { for (let j = 0; j < m; j++) { y.outputValue[j] = String(vals[j] ?? 0n); y.outputLabel[j] = String(labels[j] ?? labels[0]); } };
  const w = (name, y) => fs.writeFileSync(`${out}/${name}.json`, JSON.stringify(y));
  const reroot = (y, tagged, value) => { const r = climb(sleaf(y, 0, tagged, value), y.stateSiblings[0], y.stateLeafIndex[0], y.stateTreeDepth[0]); y.stateRoot = r.toString(); };
  const v0 = BigInt(x0.value[0]), L0 = x0.label[0];
  // honest original, as generated (all sizes)
  w('orig', x0);
  // base: copies of note 0
  const base = dup(x0); base.amountOut = '0'; setOut(base, [v0 * BigInt(n)], [L0]); w('base', base);
  // leaftag: the state root of the mutant's leaf Poseidon(commitment, timestamp)
  const lt = JSON.parse(JSON.stringify(base)); reroot(lt, false); w('leaftag', lt);
  // depth6: stateTreeDepth = p - 1 for every note, stateRoot = 0 (BinaryMerkleRoot gives 0 for a depth above the maximum)
  const d6 = JSON.parse(JSON.stringify(base)); d6.stateTreeDepth = d6.stateTreeDepth.map(() => String(P - 1n)); d6.stateRoot = '0'; w('depth6', d6);
  // range128: every spent value 1; out0 = p - 1 (not range checked), amountOut = n + 1: n = p + n - ... wraps in the field; state root recomputed for the honest leaf
  const r1 = dup(x0); r1.value = r1.value.map(() => '1'); reroot(r1, true, 1n); r1.amountOut = String(BigInt(n) + 1n); setOut(r1, [P - 1n], [L0]); r1.tokenIdOut = r1.tokenId; w('range128', r1);
  // inherit: output labels name no spent note; all value is paid out (amountOut = n * v0, tokenIdOut = tokenId), outputs 0
  const inh = JSON.parse(JSON.stringify(base)); inh.amountOut = String(v0 * BigInt(n)); inh.tokenIdOut = inh.tokenId; setOut(inh, [0n], [(BigInt(L0) + 1n) % P]); w('inherit', inh);
  // tokencons: all value paid out in another token than the notes'
  const tc = JSON.parse(JSON.stringify(base)); tc.amountOut = String(v0 * BigInt(n)); tc.tokenIdOut = String((BigInt(tc.tokenId) + 1n) % (1n << 160n)); setOut(tc, [0n], [L0]); w('tokencons', tc);
  // perlabel (n >= 2): the original notes (distinct labels L0 != L1); out0 takes all value under label L1, the others carry L0 with value 0
  if (n >= 2 && x0.label[0] !== x0.label[1]) {
    const pl = JSON.parse(JSON.stringify(x0)); pl.amountOut = '0'; const tot = x0.value.reduce((a, b) => a + BigInt(b), 0n);
    setOut(pl, [tot], [x0.label[1]]); for (let j = 1; j < m; j++) pl.outputLabel[j] = x0.label[0]; w('perlabel', pl);
  }
}
