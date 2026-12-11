// Usage: node gen.mjs <path to circomlibjs main.js> > vectors.json
import { pathToFileURL } from "node:url";
const { buildPoseidon } = await import(pathToFileURL(process.argv[2]).href);
const p = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const TAG = 3791694183000795315792098099581407680958131641292811872617553086713867485913n;
const cases = [
  [0n], [1n], [12345678901234567890n],
  [1n, 2n], [0n, 0n], [p - 1n, 7n],
  [1n, 2n, 3n], [TAG, 5n, 1700000000n],
  [1n, 2n, 3n, 4n], [11n, 22n, 33n, 0n],
];
const poseidon = await buildPoseidon();
const out = cases.map((inp) => ({
  arity: inp.length,
  inputs: inp.map(String),
  output: poseidon.F.toString(poseidon(inp)),
}));
console.log(JSON.stringify(out, null, 2));
