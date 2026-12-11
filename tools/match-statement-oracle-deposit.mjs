// Independent oracle for the statement's deposit commitment (PPStatement/Basic.lean: precommitment,
// depositLabel, commitmentOf; METADATA_STANDARD = 0), computed with circomlibjs Poseidon, not with any circuit.
//   w.pre   = h4 addrHash token value 0
//   w.label = h2 pre depositSecret
//   w.commitment = h2 pre label
// usage: DEPS_DIR=... node match-statement-oracle-deposit.mjs   (stdin: JSON list of {tokenId,value,noteAddressHash,depositSecret}; stdout: JSON list of decimal strings)
import { createRequire } from "module";
import fs from "fs";
const require = createRequire(process.env.DEPS_DIR + "/");
const { buildPoseidon } = require("circomlibjs");
const P = await buildPoseidon();
const h = (a) => P.F.toObject(P(a.map(BigInt)));
const items = JSON.parse(fs.readFileSync(0, "utf8"));
console.log(JSON.stringify(items.map((x) => { const pre = h([x.noteAddressHash, x.tokenId, x.value, 0]); const label = h([pre, x.depositSecret]); return h([pre, label]).toString(); })));
