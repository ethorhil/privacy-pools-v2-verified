# Assumptions of the statement

The numbered rows K1 to K12 (enforced by the contracts) and S1 to S10 (not enforced by any
contract) are in `properties.md`, section "Assumptions", each with file and line. This file adds
rows K13 to K23, and says which rows the Lean model uses.

Paths are under `packages/` of the pinned release (privacy-pools-v2-monorepo at the commit named in
the README). `PV` = `contracts/src/contracts/PoolVault.sol`, `KS` =
`contracts/src/contracts/Keystore.sol`.

Class: **C** the contract enforces it; **L** tree library; **H** hash or proof system; **A** admin
trust; **U** nothing enforces it.

## Where each contract check enters the Lean model

`CallChecks` in `PPStatement/Conservation.lean` is the model of what the pool checks before it
executes a call. Its conjuncts are K2, K3, K4 (with S4), K6, K7, K8 and K11. The
proof of P1 does not use K3 (a commitment recorded twice is paid in twice and can be
spent once). K3 is what makes X2 give every deposit its own label.

## Further rows

| # | Fact | Where | Class |
|---|---|---|---|
| K13 | Every leaf the pool inserts into the state tree is a three-input Poseidon output made by the contract; a zero or repeated leaf reverts. | `PV:124,167,174,223`; zk-kit `lean-imt.sol` 2.0.1 `_insert` | C, L |
| K14 | `block.timestamp` is hashed as a `uint256`; the model treats it as a field element. Real timestamps are far below the field size. | `PV:124,167,174,223` | U |
| K15 | The state tree and the keystore tree are capped by `maxStateTreeSize` and `maxKeystoreTreeSize`, documented as 2^22 and 2^18. They are admin settings, not constants. Nothing on chain caps the association-set tree; the SDK caps it at 2^18. The honest direction (T10, R4) assumes depths of at most 22, 18 and 18. | `PV:125,177,224,289-295`; `KS:138-144,211`; `core-sdk/src/services/ASPClient.ts:73-94` | C, A, U |
| K16 | `insertMany` leaves the tree as repeated `insert` would, and `update` with correct siblings replaces one leaf. Insertion is proved against a Lean transcription of the library (`treeAgree`, `PPStatement/TreeAgree.lean`); the other two are assumed. This refines S4. | zk-kit `lean-imt.sol` 2.0.1; `PV:395`; `KS:248-256` | L |
| K17 | K9 restated by class: that the pool takes in and pays out exactly the stated amount is enforced only for well-behaved tokens. No contract checks balances; a fee-on-transfer or rebasing token breaks the link between the model's amounts and real balances. | `PV:114-119,401-407` | U |
| K18 | The pool accepts a deposit of any value the verifier accepts; the SDK sets no bound. The honest direction speaks only of values below 2^128. | `PV:111-119`; `core-sdk/src/schemas/PoolSessionDeposit.ts:16-19` | U |
| K19 | A transact with `amountOut > 0` and `tokenIdOut = 0` is not refused by the contract. The model counts it as paid out of token 0; by T5 it needs spent notes of token 0, so by P1 a deposit of token 0. | `PV:183-189` | C |
| K21 | Deposit and transact revert while the pool is paused; ragequit does not. The model has no pause: it only removes traces. | `PV:100,141,206` | C |
| K22 | The keystore accepts any auth digest at registration. T1 and R1 require the direct-key digest `H2(0, revocableKey)`, so an account registered with another digest can neither transact nor ragequit until it updates its policy. | `KS:101-119,202-209` | C |
| K11, class | K11 of `properties.md` (verifiers exist only for 1x1 to 5x5) is a fact of the deployment plus admin trust, not of contract code: the router accepts any size with a registered verifier, and the upgrader can register sizes up to 255. The pool model requires a deployed size of every transact; a trace with another size is outside the claims. | `contracts/src/abstracts/TransactVerifierRouter.sol:30-36,88-93`; `contracts/script/helpers/AllTransactVerifiers.sol:7-27` | C, A |
| K23 | `block.timestamp` is never 0. The pool records a commitment and a spent identifier by storing the block time, and reads "not 0" as "recorded" (`PV:122,166,173,220`; tests at `PV:418,425`). The pool model's "recorded" and "spent" (K2, K3) mean this. Nothing checks it; no live chain has a zero block time. | `PV:122,166,173,220,418,425` | U |
| K20 | Native ETH is the token id `0xEeee...EEeE` in notes and in `tokenIdOut`. | `contracts/src/utils/Constants.sol:7`; `core-sdk/src/services/poolSessions/TransactOrchestrator.ts:226-238` | C |

## The storage model

`PPStatement/Storage.lean` is a model of the contracts' storage: the state tree and its
root history, the recorded commitments and spent identifiers, the keystore with registration,
update and the liveness window, and the posted association-set roots. `StorageRefines.lean`
proves that every run of it, from empty storage, is an executed trace of the pool model of
`Conservation.lean` with the same amounts paid in and out per token (`run_refines`,
`image_paid`), so P1 holds for it (`storage_P1`). So K4 and K7, which the pool model takes as
checks, follow from the storage logic as transcribed, given: one keystore for the whole run (no
replacement), registered verifier sizes are deployed sizes (K11), K16 (tree library) and K23.
The transcription of the Solidity into Lean is by hand and is itself trusted.

## Admin trust, in one place

The holder of `UPGRADER_ROLE` can replace the keystore (`PV:264-270`), the verifiers
(`PV:273-286`; `contracts/src/abstracts/TransactVerifierRouter.sol:30-36`), the association-set
registry (`PV:257-262`), the tree caps (`PV:289-295`; `KS:138-144`), the keystore's liveness
window (`KS:130-135`, no bound), and the code of the pool and the keystore (UUPS, `PV:410`,
`KS:194`). The statement assumes none of this happens during a sequence (K7, S9). Replacing the keystore is the sharp case: an
account could register a second nullifying key and spend its spent notes again.

## Assumptions left to the proof and the comparison

Tested, not proved; the evidence is in `match/REPORT.md`.

- K1: every public signal is below the field size (the verifier contracts are not among the statement's sources).
  Section "Public signals >= r are rejected by every verifier".
- S3(a): each deployed verifying key uses every public signal, `context` included. Section "Context test", for
  `context` on the 26 keys that have one.
- S7: the circuits' Poseidon is the contracts' and the SDK's. For the copy against circomlibjs: 10 vectors
  (`PP/Vectors.lean`); for the copy against the deployed circuits: the comparison of the constraint files.
