# Report: Privacy Pools v2 circuits

Scope: `privacy-pools-v2-monorepo` release `v1.0.2` (`1ee57b03`), all 27 deployed circuits:
`deposit`, `ragequit` and `transact_NxM` for N, M in 1..5. Statement: `statement/`. Proof: `PP/`.
Comparison evidence: `match/REPORT.md`.

This work was produced by AI agents (Anthropic's Claude models) directed by the repository owner.
The Lean kernel checks the proof; the statement, the comparison scripts and this report have had
no independent human audit (see `README.md`).

## 1. Result

The logic is proved: a Lean copy of Deposit, Ragequit and Transact (every size from 1x1 to 5x5, in
one proof) satisfies the statement with no hypotheses and only Lean's three standard axioms; honest
inputs are accepted, and the outputs are determined by the inputs. The copy is the deployed
circuit: for each of the 27 deployed constraint files the comparison is **exact after adjustment**.

No difference between copy and deployed circuit was found at any size, and nothing was found wrong
with the deployed circuits. The live verifiers on all seven EVM chains carry the 27 pinned keys.

What remains is in the three columns below: the match is a tested link, made by one tool; the
contracts are assumed as named in the statement; the admin's powers are outside.

## 2. Proved, tested, trusted

| Proved (Lean, `tools/check-proof.py`: 60 theorems and one smoke test) | Tested (`match/REPORT.md`) | Trusted |
|---|---|---|
| **Top theorem** `PP.Top.top`: if the copy's constraints hold for a Deposit, a Ragequit or a Transact of any size 1x1 to 5x5, items 1 to 14 of the statement hold for the public values in verifier order. No hypotheses. | **Copy = deployed constraint file, all 27: exact after adjustment.** Same accepted assignments up to helper wires that the common wires determine; inverse helper wires of zero tests carry the opposite sign (in Transact, 62 at 1x1 to 274 at 5x5); nothing else. Per circuit: a planted one-row difference is detected, and a witness of the copy proves under the deployed key. | Groth16 on BN254 and the trusted setup of the 27 keys. |
| **Sequences** `PP.Top.top_sequences`: joined to the statement's three claims over any sequence of operations (per token, per label, approved labels only). | **Deployed files are the pinned ones**: all 27 constraint files rebuild byte-identically from the pinned sources; all 27 keys verify against them and the public powers-of-tau file; key hashes equal `CEREMONY.md`. | The Lean kernel; axioms `propext`, `Classical.choice`, `Quot.sound`. No `native_decide` under any listed theorem. |
| **Completeness**: honest inputs satisfy the copy (`PP.Top.Deposit.d2`, `PP.Top.TransactComplete.t10`, `PP.Top.Ragequit.r4`). | **Live keys**: on Ethereum, Citrea, BNB Chain, Optimism, Base, Arbitrum and Robinhood Chain the pool's 27 verifiers carry exactly the pinned keys; code identical to the release (189 of 189); read on 30 Nov and 1 Dec 2026, one block per chain. | CLean's compiler from the copy to constraint files; Circom 2.2.3; snarkjs; the comparison tool (one version for all 27, with planted-difference and crossed-pair controls; no second tool). |
| **No under-constraint**: outputs determined by inputs (`PP.Top.d3`, `.t11`, `.r5`). | **Run and tamper** with the copy's own files: all 27 circuits; per Transact size 54 to 171 accept/reject cases agree with the deployed circuit. **Context** cannot be changed on an honest proof: 78 of 78 rejected on the 26 keys that have one. **Public values at or above the field size** are rejected by all 27 verifiers. | Poseidon: no collision among values a sequence names (appears in the claims as "unless two named values collide"). |
| **Mutants in Lean**: 2 Ragequit and 5 Transact seeded bugs are each refuted by a named property; the Transact bugs are seeded in the template for all sizes, each with a counterexample at one small size. | **Mutants, concrete**: Deposit 12 (7 caught), Ragequit 3 (2 caught), Transact at 1x1, 2x2, 5x5 (5 or 6 of 6 caught). **Public-value order** of all 27 keys equals the statement's. **Poseidon** of the copy equals circomlib's on 10 kernel-evaluated vectors. | The contract assumptions of the statement (K1 to K23, S1 to S10 in `statement/ASSUMPTIONS.md`), as named, each with file and line. Not proved here. |
| In the statement package: the three sequence claims, 11 wrong circuits each breaking one, the storage model tied to the claims. | | That the admin does not act: keystore, verifiers, registry and code can be replaced by the upgrader role. |

Not covered: the Solidity contracts themselves, the Stellar verifiers, privacy, the SDK.

## 3. Match level, per circuit

All 27: **exact after adjustment**. One line per circuit: `match/results/final-match/TABLE.md`;
logs per circuit in the folders next to it.

What "exact after adjustment" means here, and what it does not:

- It is a comparison of the two constraint files, not of test runs: the same linear relations
  among the common wires, the same quadratic rows, every other wire determined by those.
- The adjustments are named. Helper wires that exist on one side only. A sign on the inverse wires
  of zero tests, which comes from CLean's way of writing that gadget. One zero test (on the amount
  paid out) is written the deployed way in the copy and needs no sign; the table lists it as "+1"
  at 2x3, 3x5 and 4x3 because there the tool found it by trying both signs. Either way the exact
  check decides, not the pairing.
- The pairing of wires comes from names: the copy exports where each of its wires comes from
  (`PP/Export/Origins.lean`), and this is joined with the names in the deployed `.sym` files. The
  pairing is only a proposal: a wrong pairing makes the check fail, it cannot make it pass. Per
  Transact size, 14 of 15 deliberately crossed pairings are rejected (15 of 15 at 1x1); the 15th
  crosses two wires that are the same function of one input. Ragequit needed five wires paired by
  value; all others by name.
- It rests on one tool. Its self-tests can fail and do; there is no independent second
  implementation. The proof under the deployed key, per circuit, is a second check on the
  witnesses tried (one to three per circuit) that what the copy accepts, the deployed circuit
  accepts. It says nothing about other assignments.

## 4. Assumptions not closed

- **The copy's Poseidon equals circomlib's** (tested). Proved for the copy's own hash; equality
  with the deployed one rests on the match and on 10 vectors.
- **The context is bound to a proof by the verifier key**, not by a statement property (tested on
  all 26 keys with a context).
- **Every verifier rejects a public value at or above the field size** (statement K1, tested). All
  27 check it in their source before the pairing; 933 of 933 calls on the deployed code return
  false, in an EVM interpreter. Cross-check by read-only calls to the live Ethereum verifiers for
  Deposit, Ragequit and Transact 1x1: a valid proof returns true, 12 of 12 out-of-range values
  return false. The pool reverts on false (`PoolVault.sol:102, 215-218, 358-370`).
- **The keystore is not replaced or upgraded** (named in the statement); otherwise spent notes
  could be spent again.
- **A deposit's value has no range bound** in the statement.

## 5. Seeded bugs the statement cannot tell apart

Deposit d1 to d5 (no value range check; token range; context unconstrained), token above 2^160 in
Ragequit and Transact (the bound is the contract's, `ProofLibV2.sol:89`), and the per-label check
at 1x1 (redundant with one input). The Transact tree-depth mutant is caught in concrete runs at
1x1, 2x2 and 5x5 but has no Lean proof. Concrete mutant runs exist for three of the 25 Transact
sizes.

## 6. Not examined

- That the verifier mapping cannot change after the blocks read (the upgrader role can call
  `setVerifier`).
- Whether the SDK may reuse a recipient note address per label (raised by the agent session that
  checked the statement against the sources; not checked).
