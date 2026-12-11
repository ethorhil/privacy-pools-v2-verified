// Valid input.json files for the deployed circuits, built with the release's own helpers
// (packages/circuits/test/common/index.ts, copied to ./common.ts next to this file by match-gen-inputs.sh) and
// following the release's generator (scripts/generate-proofs.ts), but with the shapes randomised so that the
// semantic comparison sees varied witnesses: tree sizes, leaf positions (hence depths), values, labels, timestamps.
// usage: tsx match-gen-inputs.ts <circuit> <count> <seed> <outdir>      circuit: deposit | ragequit | transact_NxM
import { writeFileSync, mkdirSync } from "fs";
import { poseidon, calculateNoteAddressHash, calculateKeystoreLeaf, computeAuthDigestDirectKey, calculateLabelHash,
  calculateNoteCommitment, createTree, padSiblings, COMMITMENT_LEAF_TAG, EMPTY_METADATA } from "./common.ts";

const [circuit, count, seed, outdir] = [process.argv[2], Number(process.argv[3]), BigInt(process.argv[4]), process.argv[5]];
const STATE = 22, KEYSTORE = 18, ASP = 18;
let s = (seed * 0x9E3779B97F4A7C15n + 1n) & ((1n << 64n) - 1n);
function next64(): bigint { s ^= (s << 13n) & ((1n << 64n) - 1n); s ^= s >> 7n; s ^= (s << 17n) & ((1n << 64n) - 1n); return s; }
function bits(n: number): bigint { let v = 0n; for (let i = 0; i < n; i += 64) v = (v << 64n) | next64(); return v & ((1n << BigInt(n)) - 1n); }
const field = () => bits(253);                // < 2^253 < p
const below = (n: number) => Number(next64() % BigInt(n));


// Synthetic sparse tree of depth D with the given leaves at given positions: nodes off the paths of our leaves are random
// filler (not derived from leaves), nodes on a path are real Poseidon hashes, so every proof is valid for the one root.
async function synthTree(D: number, at: Map<number, bigint>, maxDepth: number) {
  const memo = new Map<string, bigint>();
  const touched = new Set<string>(); for (const p of at.keys()) for (let l = 0; l <= D; l++) touched.add(`${l}:${p >> l}`);
  async function node(l: number, i: number): Promise<bigint> {
    const k = `${l}:${i}`; const m = memo.get(k); if (m !== undefined) return m;
    let v: bigint;
    if (!touched.has(k)) v = field();
    else if (l === 0) v = at.get(i)!;
    else v = await poseidon([await node(l - 1, 2 * i), await node(l - 1, 2 * i + 1)]);
    memo.set(k, v); return v;
  }
  const root = await node(D, 0);
  // siblings above the depth are ignored by the circuit: in half of the witnesses they are random (not 0), so that the wires they feed vary
  const junk = below(2) === 0;
  const proof = async (pos: number) => { const sib: bigint[] = []; for (let l = 0; l < D; l++) sib.push(await node(l, (pos >> l) ^ 1)); while (sib.length < maxDepth) sib.push(junk ? field() : 0n); return { index: BigInt(pos), siblings: sib, depth: BigInt(D) }; };
  return { root, proof };
}
// depth: the maximum in a third of the witnesses (so that all index bits and all levels occur), else uniform
const pickDepth = (lo: number, max: number) => (below(3) === 0 ? max : lo + below(max - lo + 1));
const distinctPositions = (n: number, D: number) => { const s = new Set<number>(); while (s.size < n) s.add(below(2 ** D)); return [...s]; };

async function ragequit(): Promise<any> {
  const ownerAddress = field(), noteSecret = field(), nk = field(), rk = field();
  const leaf = await calculateKeystoreLeaf(ownerAddress, nk, await computeAuthDigestDirectKey(rk));
  const D = pickDepth(0, KEYSTORE); const idx = D === 0 ? 0 : below(2 ** D);
  const tree = await synthTree(D, new Map([[idx, leaf]]), KEYSTORE); const p = await tree.proof(idx);
  return { keystoreRoot: tree.root, ownerAddress, value: bits(128), tokenId: bits(160), label: field(), noteSecret, metadata: EMPTY_METADATA,
    privateNullifyingKey: nk, privateRevocableKey: rk, keystoreLeafIndex: p.index, keystoreSiblings: p.siblings,
    keystoreTreeDepth: p.depth };
}

async function deposit(): Promise<any> {
  return { tokenId: bits(160), value: bits(128), context: field(), noteAddressHash: field(), depositSecret: field() };
}

async function transact(n: number, m: number): Promise<any> {
  const ownerAddress = field(), nk = field(), rk = field(), tokenId = bits(160);
  const k0 = 1 + below(n); const pool: bigint[] = []; for (let i = 0; i < k0; i++) pool.push(field());
  const inLabels: bigint[] = []; for (let i = 0; i < n; i++) inLabels.push(pool[i < k0 ? i : below(k0)]); // all k0 labels occur
  const kleaf = await calculateKeystoreLeaf(ownerAddress, nk, await computeAuthDigestDirectKey(rk));
  const KD = pickDepth(0, KEYSTORE), kidx = KD === 0 ? 0 : below(2 ** KD);
  const ktree = await synthTree(KD, new Map([[kidx, kleaf]]), KEYSTORE); const kp = await ktree.proof(kidx);
  const noteSecret: bigint[] = [], value: bigint[] = [], commitments: bigint[] = [], timestamp: bigint[] = [];
  // value widths: up to 128 bits in total, so that every bit of the 128-bit range checks occurs in some witness (a bit that is 0
  // in every witness cannot be told apart from the other such bits by value); mode 0: narrow, 1: n values of 128 - ceil(log2 n) bits, 2: one giant value
  const vmode = below(3), giant = below(n), lg = Math.ceil(Math.log2(n));
  for (let i = 0; i < n; i++) value.push(vmode === 0 ? bits(100) : vmode === 1 ? bits(128 - lg) : (i === giant ? (below(2) === 0 ? (1n << 127n) | bits(127) : bits(128)) : bits(64)));
  if (value.reduce((a, b) => a + b, 0n) >= (1n << 128n)) for (let i = 0; i < n; i++) if (i !== giant) value[i] = 0n;
  for (let i = 0; i < n; i++) {
    const v = value[i]; noteSecret.push(field()); timestamp.push(bits(40));
    const nah = await calculateNoteAddressHash(ownerAddress, noteSecret[i]);
    commitments.push(await calculateNoteCommitment(nah, tokenId, v, EMPTY_METADATA, inLabels[i]));
  }
  // state tree: our n timestamped leaves at distinct random positions of a depth-SD tree (SD >= 1 when n > 1)
  const SD = pickDepth(n > 1 ? Math.max(1, Math.ceil(Math.log2(n))) : 0, STATE);
  const posList = distinctPositions(n, SD); const sleaves = new Map<number, bigint>();
  for (let i = 0; i < n; i++) sleaves.set(posList[i], await poseidon([COMMITMENT_LEAF_TAG, commitments[i], timestamp[i]]));
  const stree = await synthTree(SD, sleaves, STATE);
  // association-set tree: the hash of each distinct input label at its own position
  const ceil2 = (x: number) => (x <= 1 ? 0 : Math.ceil(Math.log2(x)));
  const AD = pickDepth(ceil2(k0), ASP); const apos = distinctPositions(k0, AD); const aleaves = new Map<number, bigint>();
  for (let l = 0; l < k0; l++) aleaves.set(apos[l], await calculateLabelHash(pool[l]));
  const atree = await synthTree(AD, aleaves, ASP);
  const labelIdx = inLabels.map((x) => pool.indexOf(x));
  // values: per output label the outputs stay within the inputs of that label; amountOut is what is left (0 in about half of the witnesses)
  const total = value.reduce((a, b) => a + b, 0n);
  const cap: bigint[] = pool.map((_, l) => value.reduce((a, v, i) => a + (labelIdx[i] === l ? v : 0n), 0n));
  const full = k0 <= m && below(2) === 0;
  const outLab: number[] = []; for (let j = 0; j < m; j++) outLab.push(full && j < k0 ? j : below(k0));
  const outV: bigint[] = new Array(m).fill(0n); const left = [...cap];
  for (let j = 0; j < m; j++) { const l = outLab[j]; const last = outLab.lastIndexOf(l) === j; const v = full && last ? left[l] : bits(128) % (left[l] + 1n); outV[j] = v; left[l] -= v; }
  const amountOut = total - outV.reduce((a, b) => a + b, 0n);
  const tokenIdOut = amountOut === 0n ? (below(2) === 0 ? 0n : bits(160)) : tokenId;
  const sS: bigint[][] = [], sI: bigint[] = [], sD: bigint[] = [], aS: bigint[][] = [], aI: bigint[] = [], aD: bigint[] = [];
  for (let i = 0; i < n; i++) { const pr = await stree.proof(posList[i]); sS.push(pr.siblings); sI.push(pr.index); sD.push(pr.depth);
    const ap = await atree.proof(apos[labelIdx[i]]); aS.push(ap.siblings); aI.push(ap.index); aD.push(ap.depth); }
  const outH: bigint[] = []; for (let j = 0; j < m; j++) outH.push(await calculateNoteAddressHash(field(), field()));
  return { stateRoot: stree.root, keystoreRoot: ktree.root, associationSetRoot: atree.root, amountOut, tokenIdOut, context: field(),
    ownerAddress, privateNullifyingKey: nk, privateRevocableKey: rk, keystoreLeafIndex: kp.index, keystoreSiblings: kp.siblings,
    keystoreTreeDepth: kp.depth, noteSecret, value, label: inLabels, tokenId, stateLeafIndex: sI, stateSiblings: sS, stateTreeDepth: sD,
    associationSetLeafIndex: aI, associationSetSiblings: aS, associationSetTreeDepth: aD, timestamp, outputNoteAddressHash: outH, outputValue: outV,
    outputLabel: outLab.map((l) => pool[l]) };
}

const ser = (o: any): any => typeof o === "bigint" ? o.toString() : Array.isArray(o) ? o.map(ser) : o && typeof o === "object" ? Object.fromEntries(Object.entries(o).map(([k, v]) => [k, ser(v)])) : o;
mkdirSync(outdir, { recursive: true });
const tm = circuit.match(/^transact_(\d+)x(\d+)$/);
for (let i = 0; i < count; i++) {
  const inp = circuit === "deposit" ? await deposit() : circuit === "ragequit" ? await ragequit() : tm ? await transact(Number(tm[1]), Number(tm[2])) : (() => { throw new Error("unknown circuit"); })();
  writeFileSync(`${outdir}/in${i}.json`, JSON.stringify(ser(inp)));
}
console.log(`wrote ${count} inputs for ${circuit} to ${outdir}`);
