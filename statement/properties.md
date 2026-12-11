# Properties: what Privacy Pools v2 must guarantee, with sources

The full property list behind `STATEMENT.md`, with the source of each property and who guarantees
it. Written top-down from the protocol documents and the standard property lists for shielded
pools, with the contracts and SDK used only for the interface. Lean: `PPStatement/Properties.lean`
(one proof at a time), `PPStatement/Conservation.lean` (sequences).

Paths are relative to `packages/` of `privacy-pools-v2-monorepo` at `v1.0.2`.
`PV` = `contracts/src/contracts/PoolVault.sol`, `KS` = `contracts/src/contracts/Keystore.sol`,
`PL` = `contracts/src/libraries/ProofLibV2.sol`, `TVR` =
`contracts/src/abstracts/TransactVerifierRouter.sol`, `NCS` =
`core-sdk/src/services/NoteComputationService.ts`, `WPS` =
`core-sdk/src/services/WitnessPreparationService.ts`. "Docs" = docs.privacypools.com, item
numbers D2.x refer to the documentation's sections as read for this list. "Zcash" = Zcash protocol specification v2026.9.1.

**Who guarantees it.** *Proof*: the circuit must guarantee it; it is a field of the soundness
structures. *Contract*: the contract does; it is an assumption (K or S row below), not something
the circuit is asked for. *Both*: the guarantee needs a proof property and a contract check.
*Derived*: proved in Lean from the proof properties, for every hash.

## The note and its hashes

H1 to H4 are Poseidon with one to four inputs, as parameters (`Basic.lean`, `Hashes`).

| Value | Formula | Source |
|---|---|---|
| note address hash | `H2(owner, noteSecret)` | `NCS:69-71` |
| precommitment | `H4(addressHash, tokenId, value, metadata)`, metadata 0 as standard | `NCS:76-78`; `core-sdk/src/constant/WitnessPreparationService.ts:7` |
| deposit label | `H2(precommitment, depositSecret)` | `NCS:83-85` |
| commitment | `H2(precommitment, label)` | `NCS:90-102`; `WPS:326-329` |
| auth digest | `H2(0, privateRevocableKey)` | `NCS:107-109`; `contracts/src/utils/Constants.sol:8-10` |
| nullifying key hash | `H1(privateNullifyingKey)` | `core-sdk/src/services/poolSessions/PoolSessionKeystore.ts:605-608` |
| keystore leaf | `H3(account, nullifyingKeyHash, authDigest)` | `KS:209,111-112`; `WPS:331-339` |
| spend identifier (nullifier hash) | `H2(privateNullifyingKey, commitment)` | `NCS:114-116`; `WPS:286-289` |
| association-set leaf | `H1(label)` | `NCS:121-123`; `WPS:175,188`; `mock-asp/src/core/AspState.ts:63` |
| state leaf of a commitment | `H3(COMMITMENT_LEAF_TAG, commitment, block.timestamp)` | `PV:124,167`; `WPS:341-344` |
| state leaf of a spend identifier | `H3(NULLIFIER_LEAF_TAG, nullifierHash, block.timestamp)` | `PV:174,223` |

All three trees are zk-kit LeanIMTs with H2 as node hash (`Tree.lean`). A Merkle path is a list of
hashing steps; its encoding is left open.

## Deposit proof

Public signals `[commitment, tokenId, value, context]` (`PL:20-25,77-106`). The pool takes in
`value` of `tokenId`, checks the context against the encrypted note data, refuses a commitment it
has seen, and inserts the commitment's leaf (`PV:97-134`).

| # | Property (one sentence) | If it failed, an attacker could | Who | Source |
|---|---|---|---|---|
| D1 | The commitment the pool records is a note of exactly the token and amount the pool took in, with standard metadata, and its label is the hash of that note's precommitment and a deposit secret. | mint a note worth more than they paid or in a pricier token; or give a dirty deposit the label of an approved one (label squatting), passing every ASP check. | Proof | Docs D2.19, D2.3; Zcash 4.18.3 (output note integrity); `PoolSessionDeposit.ts:333-345` |
| D2 | An honest depositor can always prove: any address hash, deposit secret and context, any token below 2^160 and value below 2^128. | (completeness) a circuit that refuses honest deposits. | Proof | SoK (over-constrained circuits) |
| D3 | The recorded commitment is determined by the witness and the public token and value. | have one assignment yield two commitments. | Derived from D1 | SoK V1 |
| X2 | Two deposits with the same label have the same commitment, unless H2 collides on named values; since the pool refuses a repeated commitment, every deposit gets a label no earlier deposit has. | reuse a label the ASP has approved. | Derived from D1, with K3 | Docs D2.8 |

The context and its binding to the note data: K5, S3.

## Transact proof (n notes spent, m created, for the deployed sizes 1 ≤ n, m ≤ 5)

Public signals `[nullifierHashes (n), outputCommitments (m), stateRoot, keystoreRoot, aspRoot,
amountOut, tokenIdOut, context]` in the verifier's order (`TVR:94-104`). The pool checks the
three roots, the context and the processor, refuses repeated identifiers and commitments,
inserts the new commitments' and the identifiers' leaves, and pays `amountOut` of `tokenIdOut` to
the caller (`PV:137-203,352-372`). The witness: one owner with both private keys and a keystore
path; for each spent note its secret, value, token, label, timestamp and two paths; for each new
note an address hash, token, value and label (`WPS:193-234`).

| # | Property (one sentence) | If it failed, an attacker could | Who | Source |
|---|---|---|---|---|
| T1 | The spender is a registered account: the leaf built from the owner's address, the hash of the nullifying key used, and the direct-key digest of the revocable key known, is in the keystore tree of the public root. | spend without the account's keys, or after the revocable key was rotated away; spend under a self-chosen nullifying key, getting a second spend identifier for the same note (see X1). | Both: proof (membership); contract (K7: root known, one fixed key hash per account) | Zcash 4.18.4 (spend authority, address integrity); Docs D2.16, D2.17 |
| T2 | Every spent note is a note of that owner and in the pool's state: its commitment, from the owner's address and a secret, its token, value, label and standard metadata, is in a commitment-tagged leaf of the state tree of the public root. | spend a note that was never created, someone else's note, a note opened at another value, token or label, or a spend-identifier leaf as if it were a note. | Both: proof; contract (K4: the root is one of the pool's) | Zcash 4.18.4 (Merkle path validity, note commitment integrity); Docs D2.5, D2.18; paper |
| T3 | Every spent note's label is in the approved set: the hash of the label is in the association-set tree of the public root. | spend value whose deposit the ASP never approved or has removed. | Both: proof; contract (K10: the latest root) and ASP (S2) | Paper (association-set membership); Docs D2.8, D2.11 |
| T4 | Each published spend identifier is the hash of the owner's nullifying key and the spent note's commitment, in input order. | spend a note under an identifier of their choice, so twice. | Proof (with K2 and X1 for the effect) | Zcash 4.16, 4.18.4 (nullifier integrity); Orchard book; Docs D2.4 |
| T5 | Value is conserved per token, as whole numbers: for every token, the value spent equals the value created plus what is paid out in that token. | create value, pay out more than was spent, pay out a token that was not spent (cross-token theft), or exploit wrap-around in field arithmetic. | Proof (with K6 for the token of a zero payout) | Zcash 4.13, 4.14 (balance, range argument); Penumbra; SoK (overflow) |
| T6 | Value never moves to another label: for every token and label, the value created under it is at most the value spent under it. | launder value from a label the ASP will remove onto a label it keeps; mint value under a label that funded nothing. | Proof | Docs D2.7, D2.8; SDK `core-sdk/src/services/poolSessions/TransactOrchestrator.ts:612-662` |
| T7 | Every created note carries the label of one of the spent notes. | (given T6, only zero-value notes) create a note whose label names no deposit it descends from. | Proof | Docs D2.8 |
| T8 | Every published new commitment is a well-formed note with standard metadata, built from the address hash, token, value and label counted in T5 and T6, in output order. | publish a commitment worth more, or of another token, than the balance accounted for. | Proof | Zcash 4.18.3, 4.18.4 (output note commitment integrity) |
| T9 | Within one proof, distinct spend identifiers mean distinct spent notes, and the pool refuses a repeated identifier in one call; so no note is counted twice in one proof. | count one note twice in the sum of T5. | Derived from T4, with K2 | Zcash 3.9; SoK R11 |
| T10 | An honest user can always transact: registered, with notes in the state tree whose labels are approved, all in one token, values below 2^128, balance and label split satisfied, any context. | (completeness) a circuit that refuses honest spends, trapping funds outside ragequit. | Proof | SoK (over-constrained) |
| T11 | The spend identifiers and new commitments are determined by the witness alone. | have one assignment yield different outputs. | Derived from T4, T8 | SoK V1 |
| T12 | The proof cannot be reused for another recipient, amount or token. Amount and token are public signals fixed by T5; the recipient (the processor and its data) is fixed only through `context`. | redirect a pending withdrawal or its fee. | Contract (K5) and proof system (S3) | Tornado whitepaper; Docs D2.9, D2.10; Zcash 4.10 |

Every transact property is claimed for the deployed sizes only: `DeployedSize n m`, i.e.
1 ≤ n ≤ 5 and 1 ≤ m ≤ 5 (`core-sdk/src/constant/ProofService.ts:1-4`;
`contracts/script/helpers/AllTransactVerifiers.sol:7-27`; K11). The relation is still one
definition for all sizes; P1 to P3 and the mutants are proved under this hypothesis, and
`CallChecks` requires it of every executed transact.

Honest conditions of T10 (`TransactHonest` in Lean): `DeployedSize n m`; the owner's leaf in the keystore
tree, every spent note's commitment leaf in the state tree, every label's hash in the
association-set tree; no zero node in any of the three trees; tree depths at most 18, 22, 18 (the
SDK's padding lengths, `core-sdk/src/constant/WitnessPreparationService.ts:21,27,33`); all notes
in one token below 2^160; every value and the total spent below 2^128; balance and per-label
split as in T5, T6, T7; `amountOut = 0` with `tokenIdOut = 0`, or `amountOut ≠ 0` with
`tokenIdOut` the token; the spent notes distinct; owner, keys, secrets and labels non-zero, owner
below 2^160.

## Ragequit proof

Public signals `[nullifierHash, commitment, keystoreRoot, owner, value, tokenId, label]`
(`PL:44-49,181-230`). The pool requires the caller to be the owner, a non-zero value, a commitment
it has created, an unspent identifier and a known keystore root; it marks the identifier spent
and pays `value` of `tokenId` to the caller (`PV:206-244`). It does not check any tree membership
of the note and never the ASP root. The witness: note secret, metadata, both private keys, a
keystore path (`WPS:292-311`).

| # | Property (one sentence) | If it failed, an attacker could | Who | Source |
|---|---|---|---|---|
| R1 | The public owner is a registered account whose keys the prover holds: the owner's leaf, from the hash of the nullifying key and the digest of the revocable key, is in the keystore tree of the public root. | exit someone else's note to themselves; exit under a second spend identifier. | Both: proof; contract (K7, K8: caller is the owner) | Docs D2.15, D2.17 |
| R2 | The public commitment is a note of the public owner with exactly the public value, token and label. | exit more than the note holds, in another token, or report a false label. | Proof (with K8: the commitment exists) | Docs D2.15 ("no partial ragequit") |
| R3 | The published spend identifier is the hash of the owner's nullifying key and the commitment, the same one a transact of that note publishes. | exit a note already spent, or spend one already exited. | Proof (with K2, X1) | Docs D2.4, D2.12, D2.15 |
| R4 | An honest owner can always ragequit a note of theirs with standard metadata, value below 2^128. | (completeness) trap a note whose label the ASP refuses. | Proof | Docs D2.20 ("ragequit recovers funds") |
| R5 | The commitment and spend identifier are determined by the witness and the public owner, value, token and label. | have one assignment yield two outputs. | Derived from R2, R3 | SoK V1 |

## Across proofs

| # | Property (one sentence) | If it failed, an attacker could | Who | Source |
|---|---|---|---|---|
| X1 | Two spends of one note, by transact or ragequit, publish the same spend identifier, unless they open the note differently (a named H2 or H4 collision) or two different nullifying keys have the same H1 hash. | spend one note twice. | Derived from T4, R3, given that each spend's key hash is the one the keystore holds for the note's owner (T1, R1 with K7) | Zcash 4.16 (i); Docs D2.4 |
| X2 | (see the deposit table) every deposit gets a fresh label. | reuse an approved label. | Derived | |

## Over sequences of operations

| # | Property (one sentence) | If it failed | Who | Source |
|---|---|---|---|---|
| P1 | Over any sequence of deposits, transacts and ragequits the pool executes, for every token, the pool has paid out at most what was paid in, unless two different hash computations named in the sequence gave the same output. | The pool is insolvent: someone withdraws other users' funds. | Derived, **proved** (`p1_fromProperties`, `ConservationProof.lean`): from D1, T1, T2, T4, T5, T8, R1 to R3 and the contract checks in `CallChecks` (K2, K4, K7, K8), for every hash | Docs D2.21 (not stated there); Zcash 4.13 (turnstile) |

| P2 | Over any executed sequence, for every token and label, the value charged to the label is at most the value deposited under it, unless a named hash event happened. A transact charges each label what its spent notes lose under it (`inSumL - outSumL`), a ragequit its public label; a deposit's label is the one its witness derives. | A label is drained beyond its deposit: value from one deposit leaves under another deposit's approval. | Derived, **proved** (`p2_fromProperties`, `PerLabel.lean`): the P1 properties plus T6 | Docs D2.8 |
| P3 | A transact charges only labels whose hash is a leaf of the association set behind the root it showed, unless a named `MemberOrBreak` event happened (S2); so value under a label the ASP never approved, or removed, leaves only by ragequit. | Value of an unapproved deposit is withdrawn privately. | Derived, **proved** (`p3_fromProperties`, `PerLabel.lean`): from T3 | Paper; Docs D2.8, D2.15 |

The argument, as proved in `ConservationProof.lean` (`P1_FromProperties` is stated in `Conservation.lean`): every created
commitment has one creation opening (K3; D1 or T8). A spent commitment is a created one: for a
transact by T2, the state-tree membership and the domain tags (any failure is a named event); for
a ragequit by K8. Its spend opening equals its creation opening, or two named H2/H4 computations
collide, so the spend sees the created value and token. All spends of one commitment publish one
identifier: the openings name one owner; T1/R1 with K7 give the owner's registered key hash; H1
is injective on the named keys or a named event; T4/R3 then give one identifier, so K2 lets only
the first spend through (within one call by T9). Per token, "value of created, unspent notes +
paid out = paid in" is then kept by every call: D1 for deposits, T5 for transacts, R2 for
ragequits. Not needed: T3, T6, T7, and K3 (fresh commitments): the proof shows the multiset of spends is contained in the multiset of created notes, which does not need created commitments to be distinct.

## What each property protects (mutants)

`PPStatement/Mutants.lean`. For each soundness property, a mutant circuit: relations that satisfy
every other property (`TMut`, `RMut`, `DMut`: all clauses but one) and a concrete trace that the
pool executes (`Executes`), that the mutant accepts, and on which a sequence claim fails with no
named hash event (`¬ Break`, checked by `decide +kernel`). The hash is a linear stand-in `LH`,
not Poseidon: a mutant only shows that the proof of the claim cannot do without the property.

| Property | Claim that fails without it | Mutant and trace |
|---|---|---|
| D1 | P1 | `mut_D1`: a deposit pays 1 and records a note of 5, which is then ragequit for 5. |
| T1 | P1 | `mut_T1`: one note of 1 spent twice, the second time with an unregistered nullifying key, so under a second spend identifier; 2 paid out. |
| T2 | P1 | `mut_T2`: a note of 10 that was never created is spent and paid out; 1 was paid in. |
| T3 | P3 | `mut_T3`: a transact pays out value under a label whose hash is not in the association set it shows. P1 and P2 are proved without T3. |
| T4 | P1 | `mut_T4`: one note spent twice under made-up spend identifiers; 2 paid out. |
| T5 | P1 | `mut_T5`: a note of 1 spent, 5 paid out. |
| T6 | P2 | `mut_T6`: notes of 1 under labels A and B merged into one note of 2 under A, then ragequit: label A is charged 2 against a deposit of 1. P1 holds on this trace; P1 is proved without T6. |
| T7 | none | P1, P2 and P3 are proved without it (their proofs use T1, T2, T4, T5, T8; T6 for P2; T3 for P3). Given T6, T7 adds only that a zero-value new note carries the label of a spent note. It protects the meaning of labels as lineage for the ASP and the wallet, not any amount. |
| T8 | P1 | `mut_T8`: the published new commitment is a note of 10 while the counted note is 1; it is then ragequit for 10. |
| R1 | P1 | `mut_R1`: one note ragequit twice, the second time with an unregistered nullifying key. |
| R2 | P1 | `mut_R2`: a note of 1 ragequit for 5. |
| R3 | P1 | `mut_R3`: one note ragequit twice under made-up spend identifiers. |

## Assumptions

### Enforced by the contracts

| # | Fact | Where |
|---|---|---|
| K1 | Every public signal of the three proofs is below `r`. **Not checked in this list**: the snarkjs verifier sources were filtered out (`contracts/src/verifiers/VerifierArtifacts.sol:13-40` imports them). Checked by the comparison in `match/` (see `match/REPORT.md`). | verifier contracts |
| K2 | A spend identifier is spent at most once, across transact and ragequit; a transact refuses one repeated within the call. | `PV:170-175,212-213,220` |
| K3 | A commitment is recorded at most once, across deposit and transact; a transact refuses one repeated within the call. | `PV:121-122,164-168` |
| K4 | Transact: the state root is non-zero and one of the pool's last `rootHistorySize` roots; each stored root is the root after a call, so the root of a prefix of the leaves. | `PV:126,179,226,354`; `contracts/src/abstracts/RootBufferUpgradeable.sol:64-96` |
| K5 | Transact: `context = keccak256(abi.encode(transactParams, noteData)) mod r` and the caller is `transactParams.processor`. Deposit: `context = keccak256(abi.encode(noteData)) mod r`. No chain id or pool address enters either. | `PV:143-149,104-108` |
| K6 | Transact: `amountOut = 0` requires `tokenIdOut = 0`; otherwise `tokenIdOut < 2^160` and is paid. Deposit and ragequit tokens are below `2^160`. | `PV:183-189`; `PL:87-91,164-168,219-223` |
| K7 | Keystore: each account registers once, with a non-zero nullifying-key hash that never changes; updates replace the auth digest only; a root is accepted while current or within the liveness window after it was superseded. **And** the pool's keystore is never replaced and never upgraded in a way that changes a registered key hash (see `ASSUMPTIONS.md`, admin trust). | `KS:202-216,101-119,181-187,226-240`; `PV:265-270` |
| K8 | Ragequit: the caller is `address(uint160(owner))` (no canonical check on `owner`), the value is non-zero, the commitment was recorded (the mapping, not the tree), the keystore root is known; the caller is paid. | `PV:208-218,232-234`; `PL:205-207` |
| K9 | Tokens move exactly the stated amounts: the pool takes in `value` at deposit and pays `amountOut` / `value`; no fee-on-transfer or rebasing tokens; the Entrypoint forwards `value` and keeps the vetting fee. | `PV:114-119,401-407`; `contracts/src/contracts/Entrypoint.sol:72-87` |
| K10 | Transact: the association-set root equals the latest posted root; posted roots are non-zero and below `r`; nothing about the set behind the root is checked. | `PV:356`; `contracts/src/contracts/ASPRegistry.sol` `updateASPRoot` |
| K11 | A transact proof goes to the verifier registered for its `(n, m)`; there are verifiers only for `n, m ≥ 1`; the deploy registers 1×1 to 5×5 (`DeployedSize`), matching the SDK's bounds `core-sdk/src/constant/ProofService.ts:1-4`. | `TVR:51-108`; `contracts/script/helpers/AllTransactVerifiers.sol:7-27` |
| K12 | Deposits reach the pool only through the Entrypoint, for enabled assets, at least the minimum amount. | `PV:100`; `Entrypoint.sol:57-92` |

### Not enforced by any contract

| # | Fact | Needed for |
|---|---|---|
| S1 | For the state tree, the named events of `MemberOrBreak` do not happen (each is a cross-arity or two-input Poseidon collision on named values). | T2 read as "the note is a leaf" |
| S2 | The posted association-set root is the LeanIMT root of the list of `H1(label)` of approved deposits, and its `MemberOrBreak` events do not happen. Unlike v1, event (a) is now a collision (an H1 output equal to an H2 output). | T3 read as "the label is approved" |
| S3 | `context` is bound to the proof: (a) in each deployed verifying key, the input point of every public signal is not the point at infinity, and a valid proof with any one signal changed is rejected; (b) Groth16 is weakly simulation-extractable (Baghery, Kohlweiss, Siim, Volkhov, ePrint 2020/811). | T12 |
| S4 | The contracts' insertions (`insert`, `insertMany`, `update` of zk-kit LeanIMT) compute `imtRoot` of the leaf list. | T2, T1, P1 |
| S5 | Groth16 knowledge soundness; an honest setup; the chain from verifying keys to the Lean copy. | every property |
| S6 | No two different hash computations named by the trace have the same output (`Break`). | X1, X2, P1 unconditional |
| S7 | The circuits' Poseidon is the contracts' `PoseidonT4` and LeanIMT hash and the SDK's circomlibjs `poseidon`, with the argument orders above. | every formula |
| S8 | Private keys and secrets stay private; Poseidon is hard to invert; proofs are zero-knowledge. | "only the owner can spend" |
| S9 | The deployed contracts are the pinned sources; holders of `UPGRADER_ROLE` (verifiers, keystore, ASP registry, pool upgrades) and the ASP postman are trusted. | every K row |
| S10 | keccak-256 mod `r` is collision resistant. | K5 (context binds the parameters) |
