// M3: compile the release's 27 snarkjs verifier contracts with the project's solc settings (foundry.toml:
// solc 0.8.32, via_ir, evm prague, optimizer 10,000 runs) and compare the runtime bytecode with the code
// deployed on every chain (saved by match-m3-onchain.mjs as <chain>-<circuit>-<addr>.hex). The deployed
// contracts are empty subclasses (VerifierArtifacts.sol), so only the trailing CBOR metadata may differ; both
// sides are compared with the CBOR trailer cut off (its length is in the last two bytes).
// usage: DEPS_DIR=.../deps node match-m3-compile.mjs <circuits build dir> <m3 dir with *.hex> [variant ...]
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const solc = require("solc");
console.log("solc", solc.version());
const build = process.argv[2], dir = process.argv[3];
const names = ["deposit", "ragequit"];
for (let n = 1; n <= 5; n++) for (let m = 1; m <= 5; m++) names.push(`transact_${n}x${m}`);
const variants = [
  { viaIR: true, evmVersion: "prague" }, // the project's settings
  { viaIR: false, evmVersion: "prague" },
  { viaIR: true, evmVersion: "cancun" },
];
const strip = (hex) => { const n = parseInt(hex.slice(-4), 16); return hex.slice(0, hex.length - 2 * (n + 2)); };
const files = fs.readdirSync(dir).filter((f) => f.endsWith(".hex"));
const tally = {};
for (const c of names) {
  const src = fs.readFileSync(`${build}/${c}/groth16_verifier.sol`, "utf8");
  const deployed = files.filter((f) => f.split("-").slice(1).join("-").startsWith(c + "-")).map((f) => [f.split("-")[0], fs.readFileSync(`${dir}/${f}`, "utf8").trim()]);
  for (const v of variants) {
    const input = { language: "Solidity", sources: { "V.sol": { content: src } },
      settings: { viaIR: v.viaIR, optimizer: { enabled: true, runs: 10000 }, evmVersion: v.evmVersion, metadata: { bytecodeHash: "none" },
        outputSelection: { "*": { "*": ["evm.deployedBytecode.object"] } } } };
    const out = JSON.parse(solc.compile(JSON.stringify(input)));
    const err = (out.errors || []).filter((e) => e.severity === "error");
    const key = `viaIR=${v.viaIR} evm=${v.evmVersion}`;
    if (err.length) { console.log(c, key, "ERROR", err[0].message); continue; }
    const mine = strip(out.contracts["V.sol"].Groth16Verifier.evm.deployedBytecode.object);
    const res = deployed.map(([chain, d]) => `${chain}:${strip(d) === mine ? "IDENTICAL" : "differs"}`);
    const same = deployed.filter(([, d]) => strip(d) === mine).length;
    (tally[key] ||= { same: 0, total: 0 });
    tally[key].same += same; tally[key].total += deployed.length;
    console.log(`${c} ${key}: ${mine.length / 2} B vs deployed ${deployed.map(([, d]) => strip(d).length / 2)[0]} B; ${res.join(" ")}`);
  }
}
console.log("\nTOTAL (circuit x chain pairs with identical runtime code, CBOR trailer cut off):");
for (const [k, t] of Object.entries(tally)) console.log(`  ${k}: ${t.same} of ${t.total}`);
