# Comparison with the deployed circuits: evidence

Every result in this document is **tested**, not proved, and names the command and the output file. Outputs are in
`match/results/`, scripts are in `tools/`. Work files (downloads, builds) go in `match/work/`, which is not in git.

Pinned release: `privacy-pools-v2-monorepo` tag `v1.0.2` = `1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da`, read from
`upstream/privacy-pools-v2-monorepo` (overridable with the `UPSTREAM` environment variable).

## Summary

Scope of every claim: files under `match/results/`; the statement is the frozen one in `statement/` (tool output and file
names call it `statement-v1` = `961cd6e`); the circuit copy is the export of `PP/` (`PP/Export/`; re-exports are
byte-identical); deployed files = the pinned release build (LFS, M0). Status as of 1 Dec 2026. Details and commands are in
the sections below. The labels M0 to M7 name the kinds of check: M0 files
fetched, M1 rebuild from source, M2 ceremony keys, M3 live verifiers, M4 comparison of constraint files, M5 run and tamper,
M6 differential runs against the deployed witness generator, M7 mutants (seeded bugs).

### 1. Level reached for each of the 27 circuits

| circuit(s) | level | basis |
|---|---|---|
| deposit | **exact after adjustment** | M4 semantic EQUIVALENT UP TO HELPER WIRES (73 deployed-only helper wires, determined by linear rows); step 4 verifies. Final run, with the final tool in pairing mode (names only), planted differences DIFFERENT, step 4 OK: `match/results/final-match/deposit/` |
| ragequit | **exact after adjustment** | same (helpers 56 copy / 533 deployed); final tool, pairing mode with the by-value fill for 5 wires (stated), planted DIFFERENT, step 4 OK: `match/results/final-match/ragequit/` |
| transact, all 25 sizes 1x1 .. 5x5 | **exact after adjustment** (per file) | final match, one tool version, pairing PROPOSED from names (the copy's origin export plus a table learned from 1x1), then the same exact checks: EQUIVALENT UP TO HELPER WIRES at every size; crossed-pair control 14/15 (1x1 15/15) variants DIFFERENT, the 15th is an interchangeable pair (same affine function of interface input 36); planted one-row difference (quadratic and linear) DIFFERENT at every size; step 4 (copy witness under the DEPLOYED key, verified with the DEPLOYED vkey) OK at every size. Named scalings: -1 on IsZero inverse wires (62 at 1x1 .. 274 at 5x5), **+1 on `main.amountOutIsZero.inv` at 2x3, 3x5, 4x3**. Table: `match/results/final-match/TABLE.md`; section "Final match of all 25 Transact sizes" |

"Exact after adjustment" means: same accepted assignments of the common wires, helper wires determined by the common ones,
differences only in constraint order, signal naming, merged linear constraints, one named constant scaling. No size shows a
real difference.

Meaning of the three layers behind the table: M1 (below): all 27 deployed .r1cs rebuild byte-identically from the pinned
sources with Circom 2.2.3 at O1; M2: all 27 zkeys verify against their r1cs and the named ptau, ceremony transcript checked;
M0: zkey hashes equal CEREMONY.md.

### 2. Keys the live verifiers carry (M3, re-read 1 Dec 2026)

On all seven chains (Ethereum, Citrea, BNB Chain, Optimism, Base, Arbitrum, Robinhood Chain) the pool
`0x0Eb42804BF897662aF851370eaeAdcDBEC1b97ed` (proxy; implementation `0x5f89cd5c...`, code keccak `0x50aeafdf...e844`) uses 27
verifiers whose runtime code carries exactly the pinned `groth16_vkey.json` constants of the circuit they serve, and no other
pinned key: **27/27 on each chain**; code byte-identical to the release verifiers compiled with the project settings (189/189,
M3). Re-read blocks: Ethereum 26,532,407; Citrea 15,995,549; BNB 136,729,695; Optimism 160,247,446; Base 64,516,481; Arbitrum
529,026,355; Robinhood 127,018,489. The 1 Dec re-read gives the same verifier addresses and code hashes as 30 Nov (diff of the
two outputs, apart from block numbers, is empty): `match/results/m3-onchain-reread-final.txt`,
`match/results/m3-summary-reread-final.json`. Not examined: that the verifier mapping cannot change later (the upgrader role can
call setVerifier); one block per chain.

Public-signal field check (statement K1): all 27 release verifiers check every public signal against r before the pairing and
return false for a signal >= r: source check of all 27 plus 933 concrete calls on the deployed code, none accepted, control
reaches the precompile (section "Public signals >= r are rejected by every verifier", `match/results/m3-fieldcheck-public-signals.txt`);
confirmed on a real EVM by read-only eth_call to the live Ethereum verifiers of deposit, ragequit and transact_1x1: valid
deployed-key proof true, any public signal s+r or r false (12/12; `match/results/m3-k1-live-ethcall.txt`); the pool reverts on
false at PoolVault.sol:102, :215-218, :358-370 (monorepo 1ee57b03a7a6).

### 3. Run (M5) and context

Deposit, ragequit and all 25 transact sizes: with the copy's own files and a test key, honest proof verifies, every tampered case
yields a proof the verifier rejects (a proof was produced each time). Context of an honest proof cannot be changed (sections "M5"
and "Context test", and the sizes table).

### 4. Mutants (M7), against the frozen statement

- Deposit d1-d12: d6-d12 caught, d1-d5 accepted but not forbidden (not told apart; classification in the Deposit mutants
  section).
- Ragequit: depth6 caught (R1), nullifier caught (R3), token160 accepted and NOT forbidden (R1-R3 hold; the bound is the
  contract's).
- Transact 1x1, 2x2, 5x5: leaftag (T2), depth6 (T2), range128 (T5, T6), inherit (T7), tokencons (T5) caught at all three sizes;
  perlabel caught (T6) at 2x2 and 5x5, **no forbidden input at 1x1** (redundant with one spent note). Every caught case: accepted
  by the mutant's r1cs (snarkjs wtns check), forbidden by the independent oracle, proof under a test key verifies.
- Not told apart by the statement: Deposit d1-d5, Ragequit token160, Transact token160 (reasoned, not
  exported), Transact perlabel at 1x1 (redundant, n=1).

### 5. Open and caveats

- An earlier approach that searched for the wire pairing by value did not conclude for sizes 2x2 and above; the final method
  uses wire names exported from the copy (`PP/Export/Origins.lean`) joined with the deployed .sym names, and an exact check
  decides.
- The name pairing is a proposal; the claim is only what the exact checks of the tool establish (self-tests and planted
  differences below). The origin export and the table learned from 1x1 are untrusted inputs; a wrong name gives DIFFERENT, not a
  false EQUIVALENT (crossed-pair control: 14 of 15 variants rejected per size; the 15th is an interchangeable pair).
- "Exact after adjustment" is not "identical file": the proving keys differ; step 4 shows that the copy's witness, mapped through
  the matching, proves under the DEPLOYED key.
- The sign +1 on `main.amountOutIsZero.inv` (2x3, 3x5, 4x3) was found by trying the two signs per gadget class (the exact check
  decides); the first failure at 2x3 (one quadratic row) was caused by the tool, not by a difference between the files.
- Ragequit needs the by-value fill for 5 wires (not names only); Deposit and the 25 sizes are names only. Witnesses: 3 per size
  (verdicts do not depend on them).
- Not done: mutants for sizes other than 1x1, 2x2, 5x5 (template shared); a check that later upgrader actions (setVerifier)
  cannot change the verifier mapping.

## M0. Release build files fetched, zkey hashes: tested

**Reading.** All 135 Git LFS objects of `packages/circuits/build/**` (27 each of `.r1cs`, `.sym`, `.wasm`, `.zkey`,
`groth16_verifier.sol`; 1,718 MB) are fetched and each object's sha256 equals its LFS pointer. The sha256 of all 27
`groth16_pkey.zkey` equals the value in `CEREMONY.md` (27 of 27). git-lfs is not installed; `tools/match-lfs-fetch.py`
uses the repository's LFS batch endpoint (same objects `git lfs pull` fetches) and overwrites the pointer files in
`upstream/privacy-pools-v2-monorepo` (so `git status` there shows 135 modified files).
Output: `match/results/m0-zkey-sha256.txt`. `ppot_0080_18.ptau` (302,083,218 B) sha256 `96932202...e711` equals
`CEREMONY.md`; `transcript.json` (release `v1.0.0`, not `v1.0.2`) sha256 `9f8b09b4...cb339` equals `CEREMONY.md`.

## M1. Rebuild of the deployed files from the pinned sources: tested, byte-identical

**Reading.** With Circom **2.2.3** at optimisation level **`--O1`** (also the Circom default), all 27 circuits rebuilt
from the pinned `.circom` sources have `.r1cs`, `.sym` **and `.wasm`** byte-identical (`cmp`) to the committed
`build/<c>/<c>.{r1cs,sym}` and `build/<c>/<c>_js/<c>.wasm`: 27 of 27 for each of the three files. `--O0` and `--O2`
differ in all four circuits tried (deposit, ragequit, transact_1x1, transact_2x2). **Inference:** the committed
files were made at `--O1` by Circom 2.2.3 (the version CI installs: `.github/workflows/ci-circuits.yml` downloads
`v2.2.3`; the sources say `pragma circom 2.2.3`). The witness `.wasm` is reproduced too.

- Circom built from source: `iden3/circom` tag `v2.2.3` = `ad44e915a12bb047b05745c2884aad9cc8326bc6`,
  `cargo build --release`, Mac arm64 (binary sha256 `ff45d594...8e0`). Not a downloaded binary.
- Recipe: circomkit 0.3.4 `compileCircuit` (`--sym --r1cs -p bn128 -o OUT -l <include>.. --inspect --wasm --O1`) on the
  main files the release commits in `packages/circuits/circuits/main/`; includes `node_modules` and
  `node_modules/circomlib/circuits`. circomkit itself was not run. npm packages: circomlib 2.0.5, snarkjs 0.7.5,
  circomkit 0.3.4, `@zk-kit/binary-merkle-root.circom` 2.0.0, viem 2.45.3; npm's integrity hashes equal those in
  the release's `pnpm-lock.yaml` for circomlib, circomkit, snarkjs and the zk-kit package.
- Commands: `tools/match-m1-rebuild.sh match/work/bin/circom-2.2.3 c223 O1`, then `tools/match-m1-compare.sh`.
  Outputs: `match/results/m1-compare.txt` (27 circuits, O1), `match/results/m1-levels.txt` (default, O0, O1, O2 on 4).
- Sizes (`snarkjs r1cs info` of the rebuilds, which equal the committed files): deposit 2,061 constraints; ragequit
  13,440; transact_1x1 37,672; transact_5x5 142,741 (all under 2^18 = 262,144, the ptau size).

## M2. Ceremony keys were made from the committed constraint files and the named ptau: tested

**Reading.** `snarkjs zkey verify build/<c>/<c>.r1cs ppot_0080_18.ptau build/<c>/groth16_pkey.zkey` (snarkjs 0.7.5)
prints `ZKey Ok!` for **all 27 circuits** (exit code 0; 7 s for deposit to 50 s for transact_5x5; 8 threads).
The `.r1cs` is the committed one, which M1 shows is byte-identical to the rebuild from the pinned sources; the ptau is
`ppot_0080_18.ptau` with sha256 `96932202...e711` as named in `CEREMONY.md`. So each ceremony key was made from exactly
this constraint file and this phase-1 file, plus the 501 contributions the verify prints.
Transcript (`transcript.json`, sha256 equal to `CEREMONY.md`): for each of the 27 circuits, contributions 1..500 printed by
`zkey verify` equal the transcript's `serverContributionHash` in order; contribution 501 equals `finalContributionHash`;
beacon generator equals the transcript's `beaconHash` and the iteration exponent is 10; `finalZkeyHash` equals the zkey's
sha256; the chain hash recomputed as `sha256(prev || serverContributionHash)` equals every receipt's `chainHash` and
`finalChainHash`; the transcript's verification key equals `groth16_vkey.json`. 27 of 27
(`match/results/m2-transcript-check.txt`). The check can fail: with one receipt hash altered it reports
`contribution 250 differs; chain hash 250 differs` (`match/results/m2-transcript-check-control.txt`).
- Commands: `tools/match-m2-run.sh`, `tools/match-m2-transcript-check.py`. Outputs:
  `match/results/m2-zkey-verify-summary.tsv` (per circuit start, seconds, exit code, last line), `match/results/m2-logs/`
  (last 5 lines of each log; full logs in `match/work/m2/`), `match/results/m2-transcript-check.txt`. The inputs of the run were
  checked equal to the local copies by sha256 (54 files).
- **Beacon vs RANDAO, tested** (CEREMONY.md's third transcript bullet), by execution-layer reads only (no beacon node):
  the block of slot 14,767,039 (block 25,530,584) has `prevrandao` `0xac2c3a9d...a6e5`; slot 14,767,040 was missed (no block);
  the next block, slot 14,767,041 (block 25,530,585), has `prevrandao` `0x7abe8e63...4993`. Their XOR equals
  `sha256(beaconHash)` = `0xd692b4fe...ef76`, so the beacon value is the RANDAO reveal of slot 14,767,039
  (`prevrandao(S+1) = prevrandao(S) xor sha256(randao_reveal(S))`; the epoch boundary after slot ...039 copies the mix).
  Command `tools/match-m2-randao.mjs`; output `match/results/m2-randao.txt`; RPC `ethereum-rpc.publicnode.com`.
  Trusted, not tested: that at least one of the 500 contributors
  discarded their randomness; participant identities are pseudonyms.

## M3. Live verifiers are the release verifiers, with the pinned keys: tested

**Reading.** On each of the seven chains listed in the Summary the pool's 27 verifiers (deposit, ragequit and the 25
transact N x M) each carry, as `PUSHn` immediates in their runtime code, all key constants (alpha, beta,
gamma, delta and every IC point) of exactly the pinned `build/<circuit>/groth16_vkey.json` of the circuit they
are registered for, and of no other pinned key. 27 of 27 on each chain. **The pin is right** for the keys.

- Pool: `0x0Eb42804BF897662aF851370eaeAdcDBEC1b97ed` (same on all seven; code 141 B = an ERC-1967 proxy);
  implementation slot `0x5f89cd5c3610c2ad870b1b33126d209fecdb69c7` on all seven, implementation code 16,710 B,
  keccak256 `0x50aeafdf...e844` on all seven.
- Address source: the web app's production config (`0xbow-io/privacy-pools-website-v2`, formerly `privacy-pools-v2`, tag `v1.7.0`,
  `config/prod-deployments.ts`, fetched read-only). The pinned monorepo's own registry has no mainnet entry
  (`ChainDeploymentRegistry._mainnetDeployment` reverts "mainnet not deployed yet"; it lists Arbitrum and Base
  *staging* pools with other addresses, which are not the live ones).
- How read: `depositVerifier()`, `ragequitVerifier()` and `verifiers(keccak256(abi.encode(N, M)))` (address and
  selector) on the pool, then `eth_getCode` on each verifier. Only `eth_chainId`, `eth_blockNumber`,
  `eth_getCode`, `eth_getStorageAt`, `eth_call`. Command: `tools/match-m3-onchain.mjs`
  (`DEPS_DIR=match/work/deps node tools/match-m3-onchain.mjs <circuits build dir> match/work/m3 [chainId ...]`).
  Outputs: `match/results/m3-onchain-all-chains.txt`, `match/results/m3-summary.json`.
- Blocks, 30 Nov 2026: Ethereum 26,528,177; Citrea 15,970,083; BNB 136,616,563; Optimism 160,221,983; Base
  64,261,866; Arbitrum 528,846,991; Robinhood 126,527,882. RPCs: publicnode (Ethereum, Optimism),
  `rpc.mainnet.citrea.xyz`, `bsc-dataseed.binance.org`, `mainnet.base.org`, `arb1.arbitrum.io/rpc`,
  `rpc.mainnet.chain.robinhood.com`.
- Re-read, 1 Dec 2026 (blocks in the Summary): same verifier addresses and code hashes as 30 Nov (diff of the two outputs,
  apart from block numbers, is empty). Outputs: `match/results/m3-onchain-reread-final.txt`,
  `match/results/m3-summary-reread-final.json`.
- The verifier **code** is byte-identical across the seven chains (same keccak256 for all 27); the verifier
  **addresses** differ per chain (27 of 27 differ from Ethereum's).
- **Bytecode compare, tested.** The release's 27 `build/<c>/groth16_verifier.sol` (LFS, M0) compiled with the
  project's settings (`foundry.toml`: solc 0.8.32, via_ir, evm `prague`, optimizer 10,000 runs; solc-js 0.8.32+ebbd65e5)
  have runtime bytecode **identical** to the deployed code of that circuit's verifier on every chain: 189 of 189
  (27 circuits x 7 chains), with the trailing CBOR metadata of both sides cut off (the deployed contracts are the
  empty subclasses of `VerifierArtifacts.sol`, so only the metadata hash differs). `via_ir = false` gives 0 of 189;
  evm `cancun` instead of `prague` also gives 189 of 189. Command: `tools/match-m3-compile.mjs`; output
  `match/results/m3-bytecode-compare.txt`. Key constants of the release `.sol` equal the `groth16_vkey.json` (the
  constants test above, which is on the deployed code).
- Scope: runtime code of the 27 verifiers, read at one block per chain. Not examined: whether the verifier mapping can
  change (UPGRADER_ROLE can call `setVerifier`, `setDepositVerifier`, `setRagequitVerifier`).

## Public-signal order against the statement's `ofSignals`: tested, no mismatch

**Reading.** For all 27 deployed circuits, three things agree with the order the statement reads (`DepositPublic.ofSignals` over `Fin 4`,
`TransactPublic.ofSignals` over `Fin (n+m+6)`, `RagequitPublic.ofSignals` over `Fin 7`, `PPStatement/Properties.lean`):
(a) `groth16_vkey.json` `nPublic` (deposit 4, ragequit 7, transact N x M: N+M+6) with `IC` of length `nPublic+1`; (b) the names of wires
1..nPublic in the `.sym` (the order of snarkjs's `public.json`); (c) the `uint[...] calldata _pubSignals` size in each `groth16_verifier.sol`.
- deposit: `outputCommitment, tokenId, value, context` = statement `commitment, tokenId, value, context`.
- ragequit: `nullifierHash, commitment, keystoreRoot, ownerAddress, value, tokenId, label` = statement `nullifierHash, commitment, keystoreRoot, owner, value, tokenId, label`.
- transact N x M (all 25 checked): `nullifierHashes[0..N-1], outputCommitments[0..M-1], stateRoot, keystoreRoot, associationSetRoot, amountOut, tokenIdOut, context`
  = statement `nullifierHashes, outputCommitments, stateRoot, keystoreRoot, aspRoot, amountOut, tokenIdOut, context`.

Contract side, read at the pin (not run): `ProofLibV2` reads deposit signals `[0..3]` as commitment, tokenId, value, context and ragequit `[0..6]` in the
order above; `TransactVerifierRouter._verifyProof` passes nullifiers, then commitments, then `[stateRoot, keystoreRoot, aspRoot, amountOut, tokenId, context]`.
Command `tools/match-public-signal-order.py <circuits build dir>`; output `match/results/public-signal-order.txt`.
Scope: names come from the first `.sym` label of each public wire; a mismatch of meaning that keeps the names (a wrong signal wired to a correctly named one) is
what the Lean proof and the M4 comparison cover, not this check.

## M4. Comparison tools, self-tests and the Deposit pilot: tested; level "exact after adjustment"

Tools: `tools/match-r1cs-compare.py` (strict), `tools/match-r1cs-semantic.py`
(semantic, equivalence up to helper wires; definitions in their docstrings), `tools/match-r1cs-pilot.py`,
`tools/match-pilot-ourwitness.py`, `tools/match-helper-names.py` (names the unmatched wires).

**Self-tests (the tools can fail), on the deployed `deposit.r1cs`:** strict: shuffle, A/B swap, rescale, renumber and
all together give SAME; changed coefficient, replaced wire, dropped or duplicated constraint, extra term, only-C scaled
all give DIFFERENT with the first difference printed (`match/results/m4-selftest-deposit.txt`, SELFTEST OK).
Semantic, with 48 deployed witnesses: five equivalent variants give EQUIVALENT, five mutants (undetermined helper,
dropped linear or quadratic row, wrong coefficient, pinned wire) are DIFFERENT or ERROR as expected
(`match/results/m4-semantic-selftest-deposit.txt`, OK). With 3 or 8 witnesses the semantic self-test fails
(bit wires tied by value); 48 are used.

**Pilot, copy of `deposit` (`deposit.r1cs` sha256 `51474aaa...`, `deposit.wasm` `2b993754...`) against the deployed `build/deposit/deposit.r1cs` (`9da10ae4...`):**
Command `tools/match-pilot-deposit.sh match/work/copy-deposit`; output `match/results/m4-pilot-deposit.txt`.
1. **Strict comparison: DIFFERENT, not exact.** Copy: 3,063 wires, 3,059 constraints, all 5 inputs public. Deployed:
   2,065 wires, 2,061 constraints, 3 public and 2 private inputs. (`match/results/m4-pilot-deposit-strict.txt`.)
2. **What differs.** After the same `--O1`-style reduction of both files (merge `x = y`, substitute `x = k`, write
   linear rows `0*0 = L`), the quadratic rows are 1,063 in each file and equal under a wire bijection (exact check);
   linear rows are 905 (copy) vs 978 (deployed). The 73 deployed-only wires are all Poseidon round-constant outputs
   `ark[i].out[j]` (precommitmentHasher 33, commitmentHasher 20, labelHasher 20): circomlib writes the constant addition
   as its own wire, the copy folds the constants into the next linear layer. The copy also keeps explicit `x = y` rows
   (775 merges) that `--O1` removed.
3. **Semantic: EQUIVALENT UP TO HELPER WIRES** with 48 honest witnesses of each generator (each passes
   `snarkjs wtns check` against its own `.r1cs`). Both files accept exactly the same assignments of the common wires (the
   interface wires and 1,965 internal ones); each extends in exactly one way to the 73 deployed-only wires. 8 bit wires
   tied by value were paired by search (pairing 8 of 16 passed the exact checks). Not an identical file; the deployed
   proving key does not apply to the copy's file (copy's own 3,063-entry witness against the deployed key: "Invalid
   witness length").
4. **Run on the deployed keys.** The deployed wire vector built from the copy's witness (common wires from the copy,
   the 73 helpers solved from the verified linear rows) satisfies the deployed `.r1cs`, equals the deployed
   generator's own witness in 2,065 of 2,065 entries, and a proof made from it with the deployed `groth16_pkey.zkey`
   verifies with the deployed `groth16_vkey.json` ("OK!").
5. **What on the copy's side would remove the strict difference:** (a) the copy's Poseidon gadget writing round-constant
   outputs as separate wires and merging `x = y` rows, i.e. a different CLean gadget than the pinned one; (b) the
   export marking `noteAddressHash` and `depositSecret` as private. Neither changes meaning; neither was done.

Re-run of Deposit and Ragequit with the final tool (`match/results/m4-pilot-deposit-final-tool.txt`, `match/results/m4-pilot-ragequit-final-tool.txt`): both EQUIVALENT up to helper wires, helpers 73 and 533/56, step 4 verifies under the deployed key (2065/2065 and 13464/13464 entries equal), unchanged. The semantic step alone, 48 witnesses each, with an intermediate version of the tool (`match/results/m4-semantic-deposit-ragequit-final-tool.txt`, output filtered to the verdict lines): both EQUIVALENT UP TO HELPER WIRES, unchanged (Deposit helpers 0/73, quadratic rows 1063 each; Ragequit helpers 56/533, quadratic rows 6331 each). An earlier version of the tool gave DIFFERENT on the Ragequit witnesses (tied wires paired wrongly).

## M5. Run, Deposit: tested (copy with a test setup; deployed circuit as baseline)

**Reading.** With the copy's own files (`deposit.r1cs` `51474aaa...`, `deposit.wasm` `2b993754...`) and a
**test setup** (`snarkjs groth16 setup` on `ppot_0080_18.ptau` plus one local contribution; not the deployed key, which
cannot be used with the copy, see M4), an honest proof verifies ("OK!"), and all 11 tampered cases give a proof that the
verifier rejects ("Invalid proof"): each of the 6 public signals changed by +1 with the proof unchanged; `pi_a` and `pi_c`
exchanged; a proof made from a witness with the output entry changed (checked against its own and against the honest public
signals); a proof made from a witness with an internal entry changed; a valid proof of other inputs shown with these inputs'
public signals. In every case a proof was produced and the verifier ran; none is a witness-generator refusal (the witness
file is edited by hand). Control: the same harness on the deployed `deposit` with the deployed wasm, `groth16_pkey.zkey`
and `groth16_vkey.json`: honest OK, all 9 tampered cases rejected.
Command: `tools/match-m5-run.sh <wasm> <zkey> <vkey> <in0.json> <outdir> <in1.json>`. Outputs:
`match/results/m5-copy-deposit.txt`, `match/results/m5-baseline-deployed-deposit.txt`.
Scope: generic tampering of proofs, public signals and witnesses. It does not test constraint-level cheating inputs
(for example `value >= 2^128`); those are covered by the mutants (M7) and the Lean theorems.

## M4 and M5, Ragequit: tested; level "exact after adjustment"

Copy: `ragequit.r1cs` sha256 `c3b53c2f...` (`.wasm`
`66573861...` is not used: CLean's wasm fails in `WebAssembly.compile` with "local count too large"). Deployed:
`build/ragequit/ragequit.r1cs` `b99b26f0...`. Command `tools/match-pilot-solved.sh ragequit <copy r1cs> 48 11`; output
`match/results/m4-pilot-ragequit.txt`.
1. **Strict: DIFFERENT.** Copy 19,316 wires / 19,292 constraints, 29 public inputs; deployed 13,464 / 13,440, 5 public and 24 private
   (`match/results/m4-pilot-ragequit-strict.txt`).
2. **Semantic: EQUIVALENT UP TO HELPER WIRES**, 48 honest witnesses of each side. Quadratic rows 6,331 in each file, equal under the
   matching (exact check); linear relations among the common wires equal (rank 6,443 in both); all 533 deployed-only wires and all 56
   copy-only wires are determined by the common wires through linear rows. The 533 deployed-only wires by name: Poseidon round-constant
   outputs `ark[i].out[j]` (19+360+27+13+20+20+34+20 = 513, as in Deposit), 19 `IsEqual...isz.in` wires (circomlib writes `in[1]-in[0]`
   as a wire; the copy keeps it inline) and `keystoreDepthCheck.lt.n2b.in`. Same pattern as Deposit.
3. **Copy witnesses:** by the hinted solver (`tools/match-solve.py`) from the input values: 48 of 48 pass `snarkjs wtns check` on the
   copy's `.r1cs` and have the same two outputs as the deployed generator. The solver set one wire to 0 by default
   (`default-zero: 1`; the row check holds).
4. **Run on the deployed keys:** the deployed vector built from the copy's witness equals the deployed generator's own witness in
   13,464 of 13,464 entries, satisfies the deployed `.r1cs`, and a proof made from it with the deployed `groth16_pkey.zkey` verifies with
   the deployed `groth16_vkey.json` ("OK!").
5. **M5 (copy with a test setup, witnesses from the solver):** honest OK; all 35 tampered cases (each of the 31 public signals +1, `pi_a`/`pi_c`
   exchanged, edited output witness against own and honest signals, edited internal entry, valid proof of other inputs) give a proof the
   verifier rejects ("Invalid proof"). Deployed baseline the same. `match/results/m5-copy-ragequit.txt`, `match/results/m5-baseline-deployed-ragequit.txt`.

Input generator note: the first run with real small trees (at most 6 levels) gave 76 wires tied by value and a DIFFERENT verdict; with
random-depth synthetic trees (`tools/match-gen-inputs.ts`: depth 0..18, real hashes on the proof path, random filler elsewhere) the verdict
is EQUIVALENT. A DIFFERENT with tied wires is therefore not evidence of a difference.

## Context test: changing only `context` of an honest proof is rejected: tested

**Reading.** For deposit and each of the 25 transact circuits, on the **deployed** keys: an honest proof (witness from the deployed `.wasm`, proof
from the deployed `groth16_pkey.zkey`) verifies with the deployed `groth16_vkey.json`; the same proof with the `context` public signal alone changed
(+1; a random field element; 0) gets "Invalid proof" in each of the three cases (26 circuits x 3 = 78 rejections). Controls in each circuit: a proof made
for the changed context (new witness, only `context` changed in the input) verifies, with a public signal vector that differs from the first in the context
entry only, and the old proof does not verify with the new vector. All 26 PASS. `context` is public signal index 3 (deposit) and N+M+5 (transact N x M),
checked against the `.sym` order above. The copy: Deposit copy with its M5 test key, PASS. Ragequit has no `context` signal and is not part of this test.
Files: `match/results/context-test.tsv` (one line per circuit), `match/results/context-ic.txt`. Command: `tools/match-context-run.sh <out>`,
`tools/match-context-test.py` per circuit. The copy's Transact circuits are covered in the 1x1 section and the sizes table below.

**What this test is and is not.** snarkjs's verifier is used with the deployed vkeys; M3 shows the on-chain verifiers carry the same constants and M3's
bytecode compare shows the same code as the release's generated verifiers, but no proof was sent to a chain. The test passes also for the mutant d5, whose
circuit has no constraint on `context` at all (its own test key: PASS, `match/results/context-test.tsv`, last line): the rejection comes from Groth16's binding of every
public input through its `IC` point, not from the circuit's `contextSquared` row. In all 26 deployed vkeys the `IC` point of `context` is a finite point
distinct from every other `IC` point. So the test shows that a proof does not transfer to another context under the deployed keys; it does not show that
the circuit has a constraint on `context`, and cannot tell the copy from d5.

## M4 and M5, Transact 1x1: tested; level "exact after adjustment"

Copy: `transact_1x1.r1cs` (sha256 `68c9f50f...`; `.wasm` 19.6 MB not used, as for Ragequit).
Deployed: `build/transact_1x1/transact_1x1.r1cs` `bd7674f7...`. Command `tools/match-pilot-solved.sh transact_1x1 <copy r1cs> 48 33`;
output `match/results/m4-pilot-transact_1x1.txt`.
1. **Strict: DIFFERENT.** Copy 54,557 wires / 54,502 constraints, all 81 inputs public; deployed 37,728 / 37,672, 6 public and 75 private.
2. **After the same `--O1`-style reduction of both files: quadratic rows 18,139 in each file** (copy: 36,003 rows / 36,063 wires; deployed: 37,292 / 37,352);
   the linear rows differ in number (17,864 vs 19,153), as for Deposit and Ragequit.
3. **Copy witnesses:** the hinted solver (`tools/match-solve.py`) solves 48 of 48 inputs; each passes `snarkjs wtns check` on the copy's `.r1cs` and has the
   same two outputs as the deployed generator (deployed: 48 of 48 inputs give witnesses that pass on the deployed `.r1cs`).
4. **Why a pairing by value is not enough.** The first semantic comparison (48 witnesses of each side, wires paired by value) did not conclude: all helper wires
   (181 copy-only, 1,470 deployed-only) are determined by the common wires, and the quadratic-row check is reached, but 18 reduced linear rows of the common wires
   differ between the files (ranks equal, 17,683 vs 17,683). **Reading:** the cause is the value matching, not a circuit difference: wires that are constant in every
   honest witness (570 in the deployed file, 1,993 in the copy: for example the always-zero top bits of the 6-bit depth range checks and of the 128-bit comparators)
   and duplicated gadgets on one input (for example the two `Num2Bits(128)` of each value) have equal value vectors in every witness, so they cannot be told apart by
   value; honest witnesses cannot vary them. The Deposit and Ragequit comparisons did not hit this. An earlier approach that searched for the wire pairing (by
   determining linear rows, quadratic rows and local search) therefore did not conclude for sizes 2x2 and above; the final method (section "Final match of all 25
   Transact sizes") uses wire names exported from the copy (`PP/Export/Origins.lean`) joined with the deployed .sym names, and an exact check decides.
   Input generator changes made on the way (all still accepted by the deployed circuit, 12/12 on 1x1, 2x2, 3x4, 5x1): random sibling padding above the
   depth, per-input labels (some shared) with outputs inheriting them, `amountOut = 0` in about half of the witnesses with a free `tokenIdOut`;
   `tools/match-gen-inputs.ts` draws values up to 128 bits. The reduction in `tools/match-r1cs-pilot.py` also fixes the bits of a sum of boolean-constrained wires (no effect on 1x1).
5. **M5 (copy with a test setup `groth16 setup` on `ppot_0080_18.ptau` + one local contribution, witnesses from the solver):** honest verifies; all 87 tampered
   cases (each of the 83 public signals +1, `pi_a`/`pi_c` exchanged, edited output witness against own and honest signals, edited internal entry, valid proof of other
   inputs) give a proof the verifier rejects. `match/results/m5-copy-transact_1x1.txt`.
6. **Context test on the copy:** changing only `context` (public index N+M+5 = 7, checked equal to the input's context) of an honest proof gives "Invalid proof" for +1,
   random and 0: PASS (`match/results/context-copy-transact_1x1.txt`). A first run used the wrong index (the copy has all 81 inputs public, so the last
   signal is `outputLabel`); it was caught, fixed in `tools/match-m5-copy-solved.sh`, and not used.

### Transact 1x1, M4 semantic: EQUIVALENT UP TO HELPER WIRES with one named scaling; exact after adjustment: tested

100 witnesses (inputs seed 35, both sides pass `snarkjs wtns check`); command:
`PP_STATE=state11.pkl PP_SCALE=19690 python3 -I tools/match-r1cs-semantic.py match/work/copy-transact_1x1/transact_1x1.r1cs <deployed transact_1x1.r1cs> --wit-a ours0..99.wtns --wit-b theirs0..99.wtns`;
output `match/results/m4-semantic-transact_1x1-run-r-named-scaling.txt`.
Result: all linear relations of the common wires equal (RREF rank 17682 in both files; copy 182 helper wires, deployed 1471, each determined by linear rows of the
common wires), the quadratic rows are equal as multisets, 18139 in each file, under the matching. **Named scalings (one):** the copy's wire that is the partner of the
deployed wire 19690 in the reduced file (original deployed wire 19884, `main.conservation.labelMatches[0][0].isz.inv`; copy reduced wire 35746) is -1 times it
(the copy writes `in*inv = out - 1` with `in` negated, the deployed file `in*inv = 1 - out`); this wire is 0 in every valid 1x1 witness, so no value can tell the sign,
and the exact checks (all rows) accept it only with this scaling. An invertible change of variables of one wire; the two systems then accept the same assignments of the
common wires. Pairing of other tied wires (always-constant wires, duplicated gadgets) is proposed by structure and local search; the verdict does not depend on how the
proposal was found, only on the exact checks.
The scaling step is the one named in `PP_SCALE`, applied at the state where two rows differ (`info['score'] <= PP_SCALE_MAX`, default 2).
The same result, with the final version of the tool: `match/results/m4-semantic-transact_1x1-final-tool.txt` (`PP_SCALE=19690`): EQUIVALENT UP TO HELPER WIRES, same numbers as the run above (rank 17682, 18139
quadratic rows each); the stage that pairs undetermined helper wires through their single row did not fire (no undetermined wire in 1x1).

**Planted-difference tests (must be DIFFERENT), same files, same witnesses, one row of the copy deleted (the planted copy still accepts all 100 witnesses):**
`tools/match-r1cs-semantic-planted.py drop-quad 7` (a quadratic row `(21140)*(21136)=(46802)` of the copy): DIFFERENT, with the scaling applied: "quadratic rows differ under the
matching: 0 only in file 1, 1 only in file 2 (of 18138 / 18139)" (`match/results/m4-semantic-transact_1x1-planted-drop-quad.txt`);
`drop-lin 7` (a linear row with 3 terms): DIFFERENT, linear relations differ (ranks 17681 vs 17682) (`match/results/m4-semantic-transact_1x1-planted-drop-lin.txt`).

**Step 4, Transact 1x1 (copy's witness under the deployed key): tested.** `tools/match-pilot-ourwitness.py` builds the deployed wire vector from the copy's witness 0
(values of the matched wires divided by the scaling factor, helpers from the verified linear rows, wires merged into an interface wire read from it); command with
`PP_RESUME=state11.pkl PP_SCALE=19690` (resumes the pairing state of the run above, same verdict, minutes instead of 20) in `match/results/m4-pilot-step4-transact_1x1.txt`:
the vector satisfies the deployed r1cs, all 37728 entries equal the deployed generator's own witness for the same inputs, `snarkjs wtns check` passes, a proof is produced
with the deployed `groth16_pkey.zkey` and **verifies with the deployed `groth16_vkey.json`**. (The scaled wire is 0 in this witness, so the negation does not show in the
values.) A bug found on the way and fixed: the reduction recorded a wire merged into an interface wire as unused, so one deployed product wire was projected as 0 (first
attempt: row 9231 unsatisfied, proof invalid); `reduce_o1` now records it (`alias 'i'`). Level for Transact 1x1: **exact after adjustment** (one named -1 scaling, helper wires
182 (copy) / 1471 (deployed) determined by linear rows).

## Transact sizes: run, context and differential (suite): tested, 25 of 25 sizes

Per size: `tools/match-transact-suite.sh` (hinted solver on the copy; 3 inputs; M5 honest + tampered cases through a test key of the copy; context test; M6 differential: deployed witness generator vs the copy on the same inputs, honest and edited). Files `match/results/transact-suite-transact_<size>.txt` (copy sha256 prefix in the first line of each). Size 1x1 is in `match/results/m5-copy-transact_1x1.txt`, `match/results/context-copy-transact_1x1.txt`, `match/results/m6-differential-transact_1x1.txt` (M5 pass, context pass, differential 54/54, deployed accepts 7 rejects 47).

| size | solver ok / inputs | M5 (honest verifies, tampered rejected) | context | differential agree/cases |
|---|---|---|---|---|
| 1x1 | see the 1x1 sections (100 inputs in M4, all pass wtns check) | pass | pass | 54/54 (deployed accepts 7, rejects 47) |
| 1x2 | 3/3 | pass | pass | 58/58 (deployed accepts 8, rejects 50) |
| 1x3 | 3/3 | pass | pass | 62/62 (deployed accepts 9, rejects 53) |
| 1x4 | 3/3 | pass | pass | 66/66 (deployed accepts 10, rejects 56) |
| 1x5 | 3/3 | pass | pass | 70/70 (deployed accepts 11, rejects 59) |
| 2x1 | 3/3 | pass | pass | 79/79 (deployed accepts 8, rejects 71) |
| 2x2 | 3/3 | pass | pass | 84/84 (deployed accepts 10, rejects 74) |
| 2x3 | 3/3 | pass | pass | 89/89 (deployed accepts 12, rejects 77) |
| 2x4 | 3/3 | pass | pass | 94/94 (deployed accepts 14, rejects 80) |
| 2x5 | 3/3 | pass | pass | 99/99 (deployed accepts 16, rejects 83) |
| 3x1 | 3/3 | pass | pass | 103/103 (deployed accepts 6, rejects 97) |
| 3x2 | 3/3 | pass | pass | 108/108 (deployed accepts 8, rejects 100) |
| 3x3 | 3/3 | pass | pass | 113/113 (deployed accepts 10, rejects 103) |
| 3x4 | 3/3 | pass | pass | 118/118 (deployed accepts 12, rejects 106) |
| 3x5 | 3/3 | pass | pass | 123/123 (deployed accepts 14, rejects 109) |
| 4x1 | 3/3 | pass | pass | 127/127 (deployed accepts 8, rejects 119) |
| 4x2 | 3/3 | pass | pass | 132/132 (deployed accepts 9, rejects 123) |
| 4x3 | 3/3 | pass | pass | 137/137 (deployed accepts 13, rejects 124) |
| 4x4 | 3/3 | pass | pass | 142/142 (deployed accepts 14, rejects 128) |
| 4x5 | 3/3 | pass | pass | 147/147 (deployed accepts 15, rejects 132) |
| 5x1 | 3/3 | pass | pass | 151/151 (deployed accepts 8, rejects 143) |
| 5x2 | 3/3 | pass | pass | 156/156 (deployed accepts 10, rejects 146) |
| 5x3 | 3/3 | pass | pass | 161/161 (deployed accepts 12, rejects 149) |
| 5x4 | 3/3 | pass | pass | 166/166 (deployed accepts 14, rejects 152) |
| 5x5 | 3/3 | pass | pass | 171/171 (deployed accepts 16, rejects 155) |

Every size: the deployed generator and the copy agree on every differential case (0 DISAGREE), every tampered proof is rejected by the verifier (a proof was produced each time), the context of an honest proof cannot be changed. The M4 level per size is in the next section (all 25 sizes exact after adjustment); this table is the M5/context/M6 evidence.

## Final match of all 25 Transact sizes: exact per-file match by a pairing from names: tested (one tool version)

Scope: copy = the exported `transact_NxM.r1cs`, deployed = the pinned release `transact_NxM.r1cs`; evidence per size in `match/results/final-match/transact_NxM/` (`header.txt` with the sha256 of copy, deployed, pairing and tools; `names.log` = the exact check and the crossed-pair control; `plant-drop-quad.log`, `plant-drop-lin.log`; `step4.log`; `pairing.txt.gz` = the proposal, gzip-compressed) and the table `match/results/final-match/TABLE.md`. `match/results/final-match/` is the run the claims rest on. The name export is `PP/Export/Origins.lean` (one line per copy wire: `wire<TAB>path`, in the naming of the deployed `.sym`). Reduction counts and the exact-check time at 5x5 are in `match/results/final-match-5x5-exact-check-time-selfcheck.txt`.

**Recipe per size** (`tools/match-names-size.sh`, same for all sizes):
1. Pairing PROPOSAL from names (`tools/match-join-names.py`): the copy's wire-origin export (`PP/Export/Origins.lean`; its `transact_NxM.origins.tsv` output is not kept in this repository) gives each copy wire its deployed top-level component, gadget type, child path and local position; ValueConservation inner names come from the export's `rel` column; the table (gadget type, child path, position) -> deployed inner name is learned from the exact 1x1 pairing (`match/results/final-match-accepted-pairing-transact_1x1.txt`) and is a function (0 ambiguous keys). Wires without a name (CLean product helpers) stay unpaired; names that circom removed (`.isz.out`, wire -1) go through the `.out` / `labelInherited[o].in` alias. The run uses NO value-based pairs (`PP_NOFILL=1`: "by-value fill 0" in every names.log).
2. The same exact checks as for Deposit, Ragequit and 1x1 (`tools/match-r1cs-semantic.py`, `PP_PAIRING=<pairing.txt>`): both files reduced as circom -O1 does; every helper wire of either file determined by linear rows over the common wires; equal linear space; equal multiset of quadratic rows up to the named scalings. One run, no search. Verdict at every size: EQUIVALENT UP TO HELPER WIRES.
3. Crossed-pair control inside the run: partners of two wires of one value class (and of two scaled wires) crossed; every size: 14 of 15 variants DIFFERENT (1x1: 15/15). The one that stays equivalent crosses two copy wires that are the same affine function of interface input 36 (a Poseidon-state wire `x = i36 - c`, e.g. `inputNoteCommitments[0]` / `[1]` w2): they are eliminated by the linear rows and interchangeable by construction.
4. Planted one-row difference in the COPY (drop one quadratic row; drop one linear row), same pairing: DIFFERENT at every size, both kinds.
5. Step 4: the copy's witness, projected through the verified matching, satisfies the deployed r1cs (`snarkjs wtns check`), a Groth16 proof under the DEPLOYED `groth16_pkey.zkey` is produced and verifies with the DEPLOYED `groth16_vkey.json` (snarkJS OK): every size.

**Named scalings** (only these): -1 on IsZero/IsEqual inverse wires (the count per size is in the table: 62 at 1x1 up to 274 at 5x5); **+1 on `main.amountOutIsZero.inv`** at 2x3, 3x5 and 4x3 (that zero test has the same form in both files, so its inverse wire needs no sign, unlike the IsEqual gadgets, whose input the copy writes with the opposite sign; the tool's default for an inverse wire is -1, and the sign of a zero-valued inverse wire is not fixed by values when all 3 witnesses have amountOut = 0, so the tool tries each gadget class with +1 and -1 and the exact check decides; a first 2x3 failure, one quadratic row, was caused by the tool, not by the files).

**Tool version**: one for all 25 sizes and for Deposit and Ragequit: sha256 (first 16 hex) of the files as run, also in each `header.txt`: semantic `64bb328b53549652`, planted `1e6cc97cae010a82`, step 4 `46387ebae3976a8a` (join `200297c45cde3e18`). In this repository `tools/match-r1cs-semantic-planted.py` and `tools/match-pilot-ourwitness.py` are those files byte for byte; `tools/match-r1cs-semantic.py` and `tools/match-join-names.py` differ from the files as run in comments only, so their hashes differ. Deposit and Ragequit: `match/results/final-match/{deposit,ragequit}/`; Deposit names only (table learned from its own accepted pairing, `tools/match-join-names.py`), **Ragequit with the by-value fill for 5 wires** (two Poseidon wires of NoteCommitment 0.1.0.4 have no table entry from the 1x1 learning; the names-only run is kept as `match/results/final-match/ragequit/names-nofill-DIFFERENT.log`); both: exact check EQUIVALENT, planted DIFFERENT, step 4 OK.

**What the claim rests on**: the exact checks of the tool (self-tests, planted differences in the earlier sections and here); the pairing and its origin (the copy's export and the learned table) are a proposal and not part of the claim. Witnesses: 3 per size (the verdict does not depend on them; they feed the scales by value and step 4).

| size | level | exact check | scales | crossed control | planted quad / lin | step 4 | note |
|---|---|---|---|---|---|---|---|
| 1x1 | exact after adjustment | 32 s | {-1: 62} | 15/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 1x2 | exact after adjustment | 32 s | {-1: 65} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 1x3 | exact after adjustment | 33 s | {-1: 70} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 1x4 | exact after adjustment | 26 s | {-1: 77} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 1x5 | exact after adjustment | 36 s | {-1: 86} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 2x1 | exact after adjustment | 28 s | {-1: 105} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 2x2 | exact after adjustment | 51 s | {-1: 109} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 2x3 | exact after adjustment | 265 s | {-1: 115} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0; **+1 on ['main.amountOutIsZero.inv']** |
| 2x4 | exact after adjustment | 45 s | {-1: 123} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 2x5 | exact after adjustment | 47 s | {-1: 133} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 3x1 | exact after adjustment | 39 s | {-1: 148} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 3x2 | exact after adjustment | 46 s | {-1: 153} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 3x3 | exact after adjustment | 74 s | {-1: 160} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 3x4 | exact after adjustment | 74 s | {-1: 169} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 3x5 | exact after adjustment | 306 s | {-1: 180} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0; **+1 on ['main.amountOutIsZero.inv']** |
| 4x1 | exact after adjustment | 66 s | {-1: 191} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 4x2 | exact after adjustment | 47 s | {-1: 197} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 4x3 | exact after adjustment | 205 s | {-1: 205} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0; **+1 on ['main.amountOutIsZero.inv']** |
| 4x4 | exact after adjustment | 46 s | {-1: 215} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 4x5 | exact after adjustment | 44 s | {-1: 227} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 5x1 | exact after adjustment | 51 s | {-1: 234} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 5x2 | exact after adjustment | 52 s | {-1: 241} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 5x3 | exact after adjustment | 53 s | {-1: 250} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 5x4 | exact after adjustment | 53 s | {-1: 261} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |
| 5x5 | exact after adjustment | 54 s | {-1: 274} | 14/15 DIFFERENT | DIFFERENT / DIFFERENT | OK | by-value fill 0 |

## Mutants, Deposit

### Seeded bugs in the Lean copy

Twelve seeded bugs in the **Lean copy** (`match/Mutants/Deposit.lean`, nothing under `PP/`): `honest` is the text of
`PP.Deposit.main` with proofs omitted, `d1`..`d12` each change it once. They are exported with CLean's backend
(Lean 4.35.0, Clean `71cd9a32`). **Check that `honest` is the copy:** its `.r1cs` and
`.wasm` are byte-identical to the copy's export (sha256 `51474aaa...`, `2b993754...`). So each mutant differs from the copy by
the seeded edit alone.

| Mutant | Bug | Wires / constraints | Source of the idea |
|---|---|---|---|
| d1 | 128-bit range check on `value` removed | 2807 / 2802 | finding AW-M-01 of an earlier audit round of the circuits (fixed upstream; named in the upstream repository's `agents/output/REMEDIATION_SUMMARY.md`) |
| d2 | 160-bit range check on `tokenId` removed | 2743 / 2738 | finding INS-1 of the same round |
| d3 | `value` range loosened to 129 bits | 3065 / 3061 | loosened range |
| d4 | `tokenId` range loosened to 161 bits | 3065 / 3061 | loosened range |
| d5 | `contextSquared <== context * context` removed | 3061 / 3057 | context binding |
| d6 | `tokenId` and `value` swapped in the precommitment | 3063 / 3059 | swap |
| d7 | metadata constant 1 instead of 0 | 3063 / 3059 | wrong constant |
| d8 | label hashes `noteAddressHash` instead of `depositSecret` | 3063 / 3059 | wrong input |
| d9 | commitment = Poseidon(precommitment, precommitment) (label dropped) | 3063 / 3059 | dropped input |
| d10 | output is the precommitment (final hash unused) | 3063 / 3059 | skipped step |
| d11 | precommitment is Poseidon(3), metadata dropped | 2903 / 2899 | wrong arity |
| d12 | label hash inputs in the other order | 3063 / 3059 | swap |

(The leaf-tag bug and the depth-wrap bug cannot be seeded in Deposit; they are mutants of Transact and Ragequit.)

### Pre-check against the deployed circuit: tested

**Predicate is a parameter.** `tools/match-lean-mutants-deposit.py --predicate FILE.py` takes any module with
`forbidden(inputs, output, deployed_output) -> reasons`. The one used here, `tools/match-predicate-deployed.py`, says an
assignment is forbidden if `value >= 2^128`, `tokenId >= 2^160`, or the output differs from the deployed witness generator's
output for the same in-range inputs (the deployed circuit determines the output from the inputs: M4 pilot). This is a
pre-check; the recorded result is the one against the statement below.

**Result (output `match/results/deposit-mutants-deployed-predicate.txt`, concrete values `match/results/deposit-mutants-concrete.txt`),
7 inputs (3 honest, 4 out of range):** the honest copy accepts none of the forbidden assignments (control); each of the following
mutants' `.r1cs` **accepts** (`snarkjs wtns check`, "FINISHED SUCCESSFULLY") an assignment that the deployed circuit forbids, and
for each a proof made with the mutant's own test key verifies ("OK!"): d1 (`value` in [2^128, 2^129) and near p), d2 (`tokenId`
in [2^160, 2^161) and near p), d3 (`value` in [2^128, 2^129)), d4 (`tokenId` in [2^160, 2^161)), d6 to d12 (honest in-range inputs,
output differs from the deployed one). The mutant's own witness generator did not refuse any of these; its refusals, if any, are
not counted.
**Not told apart: d5** (context binding removed). On all 7 inputs the mutant accepts exactly the assignments the honest copy
accepts: `context` is a free public input in both; the removed constraint only defines the helper wire `contextSquared`. No
accepted input differs on public values (inputs and output). Either the constraint is redundant for any statement
about public inputs and the output (context is "forced into the witness", per the source comment, and Groth16 setup in snarkjs
binds every public signal anyway), or a statement would have to say something about `context` (the frozen one does not: see the
classification below); finding #017 of the upstream repository's `audits/2026-09-consensys-diligence.md`
(open there) is the related absence (context is not bound to chain or vault).
Limits: bugs of generic kinds plus ones taken from the audit history, not an enumeration; 7 inputs; this is the Deposit copy only (Transact on
1x1, 2x2, 5x5 and Ragequit are in the sections below). Note: a grep for `SUCCESSFULLY` also matches snarkjs's `UNSUCCESSFULLY`; the
checks use `FINISHED SUCCESSFULLY`, and the input generator checks and the Deposit pilot were rerun with the same results.

### Against the statement: tested

Predicate `tools/match-predicate-statement-deposit.py`, from `PPStatement/Properties.lean`. D1 `DAccepts pub w -> pub.commitment = w.commitment H pub.tokenId pub.value` (with `w.commitment`
= h2(pre, label), pre = h4(ah, token, value, 0), label = h2(pre, depositSecret): `Basic.lean`); D2 an honest depositor
(token < 2^160, value < 2^128, ah and ds nonzero) is always accepted. The required commitment is computed by an independent oracle
(`tools/match-statement-oracle-deposit.mjs`, circomlibjs Poseidon, no circuit). Same 12 mutants and 7 inputs as above. Control: the unmodified copy violates neither D1 nor D2 on any input.

| Mutants | Result against the statement |
|---|---|
| d6 to d12 (swap, wrong constant, wrong input, dropped input, skipped step, wrong arity, swapped label inputs) | Each accepts, on 3 honest in-range inputs, an assignment whose commitment differs from the one D1 requires (D1 violated), and rejects the assignment with the statement's commitment (D2 refuted; checked by replacing the output entry of the mutant's own witness with the oracle's commitment, `wtns check` fails; the other wires are determined by the inputs). End to end: a proof under the mutant's test key verifies for the D1-violating assignment (7 of 7). |
| d1, d2, d3, d4 (range checks on `value`/`tokenId` removed or loosened) | **Not told apart by D1 and D2.** The mutant accepts `value >= 2^128` (d1, d3) and `tokenId >= 2^160` (d2, d4) with the correct commitment, which D1 allows; D2 only needs honest inputs accepted. The deployed circuit refuses those inputs. |
| d5 (context binding removed) | **Not told apart**: accepts the same public assignments as the copy. |

d1 to d5 stay in the list. The Deposit statement does not say that the circuit refuses `value >= VALUE_BOUND`
and `tokenId >= ADDRESS_BOUND` (the Transact witness validity does require value bounds, `Properties.lean:295`; Deposit D1/D2 do not).
What the contract does, read at the pin, not judged: `ProofLibV2.tokenId` reverts
unless `raw >> 160 == 0` (`ProofLibV2.sol:86-90`, so d2 and d4 are caught at the pool); no value bound was found in `PoolVault.deposit` or
`ProofLibV2` (grep for 128-bit bounds: none). d5: no statement clause mentions `context` beyond D1/D2 having it as a free public input.

The statement also holds `PPStatement/Mutants.lean` (its own seeded bugs); not compared with these mutants.

**The run against the frozen statement: tested.** Command: `tools/match-lean-mutants-deposit.py --predicate tools/match-predicate-statement-deposit.py match/work/lean-mutants-deposit
match/work/inputs/deposit-mut <deployed deposit build> ppot_0080_18.ptau match/work/lean-mutants-deposit-run-tag`; output
`match/results/deposit-mutants-statement-v1.txt`. d6 to d12 accept an assignment D1 forbids, with a proof under
the mutant's test key; d1 to d5 are not told apart (classification below).

### Classification of the five mutants the statement does not tell apart

| Mutant | Class | Reason |
|---|---|---|
| d1, d3 (value range removed / loosened to 129 bits) | **not told apart by the statement** | nothing relies on a value bound: T5 counts whole numbers; the cost of a deposit note outside the range is the depositor's own note (K18) |
| d2, d4 (tokenId range removed / loosened to 161 bits) | **covered by the contract, not by the statement** | the bound is the contract's: `ProofLibV2.sol:89` (`raw >> 160 == 0`), read at the pin |
| d5 (context binding constraint removed) | **no relation property possible**; binding is K5 + S3(a)+(b) | see the context test above |

d6 to d12 stay "caught by D1 and D2" (above). d1 to d5 are the mutants of Deposit that the frozen statement cannot refute.

## Ragequit mutants: concrete runs against the frozen statement: tested

Mutants (the copy's flags, `PP/Mutants/RagequitFlags.lean`; the flagged `main` is re-stated in `match/Mutants/Ragequit.lean`, which imports only the built `PP.Circuit.*`):
exported with CLean's backend (`lake env lean --run match/Mutants/Ragequit.lean <name> <dir>`, names honest depth6 nullifier token160). The honest export is
**byte-identical** to the export of the copy (`sha256 c3b53c2f4bdf...` both). Witnesses: hinted solver `tools/match-solve.py` on the mutant's own r1cs, each checked by `snarkjs wtns check`
on that r1cs. Statement: independent oracle `tools/match-statement-oracle-ragequit.mjs` (circomlibjs, definitions of `PPStatement/Basic.lean`, `Tree.lean` climb, `PP.Main.pathOf`) for R1-R3.
Command: `tools/match-mutants-ragequit.py match/work/lean-mutants-ragequit match/work/ragequit/scen match/work/ragequit/run`; output
`match/results/ragequit-mutants-statement-v1.txt` (with the test-key proofs below it, `tools/match-mutants-prove.sh`).

| mutant | accepted input that the statement forbids | result |
|---|---|---|
| honest (flags all true) | none | scenario inputs: accepted only the honest input, none forbidden; `keystoreTreeDepth = p-1` and `tokenId = 2^160(+5)` refused (no witness) |
| depth6 (no `Num2Bits(6)` on `keystoreTreeDepth`) | `keystoreTreeDepth = p-1`, `keystoreRoot = 0`, other inputs of an honest ragequit | accepted (wtns check PASS, proof under a test key verifies); forbidden by **R1**: the public root 0 is not the climb `1806976638...` of the owner's leaf |
| nullifier (nullifier hashes the note address hash, not the commitment) | an honest ragequit's inputs | accepted, proof verifies; forbidden by **R3**: `nullifierHash` 5146629167... != Poseidon(nullifyingKey, commitment) |
| token160 (no `Num2Bits(160)` on `tokenId`) | `tokenId = 2^160` and `2^160+5`, other inputs honest | accepted (wtns check PASS) but **not forbidden**: R1-R3 hold (R4 only quantifies over `token < 2^160`); same class as Deposit d2, not told apart by the statement (the bound is the contract's) |

The honest copy refuses the first two scenarios (a refusal of the honest file is a baseline, not a result). Transact mutants: next section.

## Transact mutants, sizes 1x1, 2x2, 5x5: concrete runs against the frozen statement: tested

Mutants: the copy's six Transact flags (`PP/Mutants/TransactFlags.lean` + `PP/Mutants/TransactVC.lean`; flagged main compiled as module `PP.Mutants.TransactFlagsDefs` in the scratch folder
`match/work/proof-scratch`, the file cut before its "reading" section; that module and the `leanpath.txt` next to it, which holds the `LEAN_PATH` of this package's build, are made by hand, not by a script). Export `tools/match-lean-mutants-transact.sh` with `match/Mutants/Transact.lean` (CLean's backend).
The honest export is **byte-identical** to the export of the copy at all three sizes (sha256 `68c9f50f...` 1x1, `2440a04f...` 2x2, `6b6d52e7...` 5x5). Scenario inputs: `tools/match-statement-oracle-transact.mjs scen`
from one honest input per size (`base`: every note a copy of note 0 so one state root fits all of them; each mutant's scenario changes only what the bug needs). Witnesses: hinted solver on the mutant's own r1cs,
`snarkjs wtns check` PASS. Statement: oracle for T1-T4, T8 (hashes, circomlibjs, definitions of `Basic.lean`, `Tree.lean`, `pathOf`), integer arithmetic for T5-T7. Both the honest copy and the oracle agree on `orig` and `base`
(accepted, none forbidden). Command: `tools/match-mutants-transact.py <NxM> <mutants> <scenarios> <out>`; outputs `match/results/transact_{1x1,2x2,5x5}-mutants-statement-v1.txt`, each with the test-key proofs
(`tools/match-mutants-prove.sh`: setup on the mutant's r1cs with the public ptau, one contribution, proof verifies) at its end.

| mutant (flag) | accepted input the statement forbids | clause | 1x1 | 2x2 | 5x5 |
|---|---|---|---|---|---|
| leaftag (no COMMITMENT_LEAF_TAG) | state root of the leaf `Poseidon(commitment, timestamp)` | T2 | caught | caught | caught |
| depth6 (no `Num2Bits(6)` on `stateTreeDepth`) | `stateTreeDepth = p-1` for every note, `stateRoot = 0` | T2 | caught | caught | caught |
| range128 (no 128-bit checks on values) | spent value 1 each, one output `p-1`, `amountOut = n+1` (wraps) | T5, T6 | caught | caught | caught |
| inherit (no label inheritance) | output label of no spent note, all value paid out | T7 | caught | caught | caught |
| perlabel (no per-label `LessEqThan`) | value of all notes moved under the label of note 1, other outputs 0 | T6 | **no forbidden input at 1x1** (one note: global conservation and inheritance imply it, so the check is redundant at this size; not a statement gap; listed under not told apart) | caught | caught |
| tokencons (no token-consistency row) | all value paid out in `tokenIdOut = tokenId+1` | T5 | caught | caught | caught |

Test-key proofs verify for every accepted-and-forbidden case (5 at 1x1, 6 at 2x2, 6 at 5x5). Sizes 1x2..5x4 share the template and were not run (mutants were run at 1x1, 2x2, 5x5). No flag for token160 exists in
the copy's Transact mutant set (the token bound is the contract's, as for Ragequit), so none was run; Ragequit's token160 is run (section above: accepted, not forbidden).
Not told apart by the statement: Ragequit token160 (R1-R3 hold; bound is the contract's), Deposit d1-d5 (Deposit mutants section), Transact token160 (reasoned, no mutant exported). Redundant constraint: Transact perlabel at 1x1.

## Public signals >= r are rejected by every verifier (statement K1): tested

**Source, all 27** (`upstream/privacy-pools-v2-monorepo/packages/circuits/build/<c>/groth16_verifier.sol`; the same code is the deployed code on all 7 chains: M3 bytecode compare 189/189). Each verifier runs
`checkField(calldataload(add(_pubSignals, 32*i)))` for every i in 0..N-1 before `checkPairing`, N = the circuit's public-signal count (deposit 4, ragequit 7, transact_NxM N+M+6: checked for each of the 27: calls present
for exactly the indices 0..N-1); the 27 `checkField` bodies are identical: `if iszero(lt(v, r)) { mstore(0, 0) return(0, 0x20) }` with `r` = the BN254 scalar field prime
21888242871839275222246405745257275088548364400416034343698204186575808495617 (checked as the constant in each file). So a signal >= r makes `verifyProof` return **false** (a 32-byte zero return, not a revert) before any
pairing work; nothing reduces a signal mod r.

**Concrete calls on the deployed code** (`tools/match-m3-fieldcheck.mjs`, output `match/results/m3-fieldcheck-public-signals.txt`; local only, no RPC: the runtime code saved by the M3 re-read of 1 Dec, Ethereum copy, run in a small
EVM interpreter written for this check, supporting only the opcodes the verifiers use before their first precompile call). Calldata `verifyProof(pA, pB, pC, pubSignals)` with a dummy proof; for every one of the 27 verifiers,
every public-signal position i and each v in {r, r+1, 2^256-1}: the call returns 32 zero bytes with no STATICCALL executed: 933 of 933 calls (deposit 12, ragequit 21, transact 24..48 each). Control for every
verifier: all signals < r (0, 1, r-1) reaches the first STATICCALL (the precompile call that follows the field checks), so false is not due to something else. Limits: the interpreter is not a reference EVM (none was installed; a download
was not made); the code path before the field check is short, and the control and the 27 sources agree. What the pool does with the returned `false` is the contract's (see below).

**Closing the interpreter caveat: the live verifiers, real EVM, read-only `eth_call` (1 Dec 2026, Ethereum block 26,532,443; no transaction): tested.**
`tools/match-k1-ethcall.mjs`, output `match/results/m3-k1-live-ethcall.txt`. Valid proofs made with the deployed proving keys (deposit and ragequit: from the deployed witness generators, as in the M5 baseline runs; transact_1x1: the
step-4 proof under the deployed key) are sent to the live verifiers of Ethereum (deposit `0xEe96Ca04...6fdf`, ragequit `0x5a065821...118f`, transact_1x1 `0x21347145...0042`). Unchanged: **true** for all three
(also an end-to-end check that deployed-key proofs verify on the live contracts). With public signal 0, or the last, replaced by `s + r` (the same residue mod r) or by `r` itself: **false** for all three, 12 of 12 calls.

**Pool lines that turn a false into a revert** (pinned monorepo `1ee57b03a7a6`, `packages/contracts/src`): deposit `contracts/PoolVault.sol:102` `require($.depositVerifier.verify(_proof), PoolVault_InvalidDepositProof())`;
ragequit `PoolVault.sol:215-218` `require($.ragequitVerifier.verifyProof(...), PoolVault_InvalidRagequitProof())`; transact `PoolVault.sol:358-370` `require(_verifyProof({...}), PoolVault_InvalidTransactProof())` with
`abstracts/TransactVerifierRouter.sol:106-107`: the staticcall must succeed and `_valid = abi.decode(_retdata, (bool))` is the verifier's bool. So an unreduced public signal makes the pool call revert.

## Running the comparison again: what it needs

The outputs in `match/results/` were made with research scripts, not a one-command pipeline. A rerun needs:

- a clone of `privacy-pools-v2-monorepo` at `v1.0.2` in `upstream/privacy-pools-v2-monorepo` (or set `UPSTREAM` to its parent
  directory), with its Git LFS build files (about 1.7 GB; `git lfs pull`, or `tools/match-lfs-fetch.py`);
- the phase-1 file `ppot_0080_18.ptau` (about 300 MB) named in the release's `CEREMONY.md`;
- Node.js with `snarkjs@0.7.5`, `circomlib@2.0.5`, `circomkit@0.3.4`, `@zk-kit/binary-merkle-root.circom@2.0.0` and
  `viem@2.45.3` in `match/work/deps`; Circom 2.2.3 for the rebuild; Python 3;
- the copy's exported files and wire names, from `PP/Export/`;
- for the on-chain checks, public RPC endpoints of the seven chains (read-only calls).

The final per-circuit check is `tools/match-names-size.sh <circuit>`: it takes a pairing of the copy's wires with the deployed
wires (made by `tools/match-join-names.py` from the copy's wire origins and the deployed `.sym` names), runs the exact
comparison (`tools/match-r1cs-semantic.py`) with crossed-pair controls, checks that a planted one-row difference is detected,
and proves a projected witness of the copy under the deployed key. Work files go to `match/work/`, which is not tracked.
