# The statement in plain English

This is the statement the Privacy Pools v2 circuits are proved against. It was written from the
contracts, the SDK, the protocol documents and standard property lists for shielded pools, by AI
agent sessions that had no access to the circuit code; a separate agent session checked it
against those sources (see the repository README on who made this work). Lean:
`PPStatement/Statement.lean` (`HoldsForSignals`, the whole statement as one proposition),
`Properties.lean` (one proof), `Conservation.lean` and `PerLabel.lean` (sequences).

## In short

- **What is claimed.** Every accepted deposit, transact or ragequit proof guarantees items 1 to
  14 below. From them it is proved, for any sequence of operations the pool executes: per token
  the pool never pays out more than was paid in; no deposit's label is charged more than the
  deposit's value; a transact spends only approved labels.
- **Under what.** Named assumptions about the contracts (each with file and line), and no Poseidon
  collision between values the sequence itself names.
- **Not covered.** The admin can swap the keystore, and then spent notes could be spent again: a
  design point of the contracts, not of the circuits. That recipient and fee cannot be swapped
  rests on a test of the deployed verifiers, not on this proof. No proof names the chain or the
  pool.
- **Choices made in the statement.** The label rule (item 8) is required. "Honest" means
  values below 2^128 and block times below 2^64. One owner per transact.

The rest of this page is the detail behind these four points.

**Terms.** H1 to H4 are Poseidon with one to four inputs. `PoolVault.sol` is written PV,
`Keystore.sol` KS, `ProofLibV2.sol` PL.

- Note address = `H2(owner, noteSecret)`. Precommitment = `H4(noteAddress, token, value, metadata)`.
  Commitment = `H2(precommitment, label)`. Standard metadata is 0.
- A deposit's label = `H2(precommitment, depositSecret)`. Notes made later inherit a label.
- Spend identifier ("nullifier hash") = `H2(nullifyingKey, commitment)`.
- Keystore leaf of an account = `H3(account, H1(nullifyingKey), H2(0, revocableKey))`.
- State-tree leaves: `H3(tagC, commitment, blockTime)` for a new note, `H3(tagN, spendIdentifier,
  blockTime)` for a spend. Approved-set leaf = `H1(label)`. All three trees pair nodes with H2.

## What an accepted proof guarantees

Each line says that private values with the stated property exist. That the prover knows them is
a property of Groth16; that nobody else does is an assumption about Poseidon and the wallet. The
public values are read in the order the verifier receives them, and that order is part of the
statement.

**Deposit proof** (public, in order: commitment, token, value, context)

1. **The note is worth what was paid.** The commitment is a note of exactly the public token and
   value, standard metadata, and its label is `H2` of its own precommitment and a secret. (D1)
   Rules out a note worth more than was paid, and a deposit that picks an already approved label.
2. **Honest deposits can be proved**: note address and deposit secret non-zero, token below 2^160,
   value below 2^128, any context. (D2)

**Transact proof** (spends n notes, creates m, each 1 to 5; public, in order: n spend identifiers,
m new commitments, state root, keystore root, approved-set root, amount out, token out, context)

3. **The spender holds the keys of one registered account.** The keystore leaf built from one
   owner address, the hash of the nullifying key used and the revocable key known has a Merkle
   path to the keystore root shown. (T1) The account's Ethereum key is not needed: anyone may send
   the transaction.
4. **Every spent note is that owner's and is in the pool.** Its commitment, from the owner's
   address and a secret, its token, value, label and standard metadata, sits in a note leaf with a
   Merkle path to the state root shown. (T2)
5. **Every spent note's label is approved.** `H1(label)` has a Merkle path to the approved-set root
   shown. (T3)
6. **Each spend identifier is `H2` of the owner's nullifying key and that note's commitment**, in
   order. (T4)
7. **Value is conserved per token.** For every token: value spent = value created + amount paid
   out in that token, in ordinary whole numbers with no wrap-around. (T5)
8. **Value never moves to another label.** For every token and label, the value created under the
   label is at most the value spent under it (T6), and every new note carries the label of a spent
   note (T7; beyond T6 this only concerns new notes of value 0).
9. **Every new commitment is a well-formed note** with standard metadata, of the token, value and
   label counted in 7 and 8, in order. (T8)
10. **Honest transacts can be proved** (T10). Honest means, by the statement's choice (`TransactHonest`): one
    owner below 2^160 whose leaf is in the keystore tree; the spent notes distinct, each in the
    state tree with a block time below 2^64, each label in the approved set; all notes in one
    token below 2^160; every value and the total spent below 2^128; 7 and 8 satisfied; nothing paid
    out with token 0, or an amount paid out in the notes' token; state, keystore and approved-set
    trees at most 22, 18 and 18 deep with no zero node; owner, keys, secrets and labels non-zero.

**Ragequit proof** (public, in order: spend identifier, commitment, keystore root, owner, value,
token, label)

11. **The prover holds the keys registered for the public owner**: as 3, for the owner shown. (R1)
    The contract pays the sender, who must be the low 160 bits of that owner value (PV:208, with
    no check that the value is an address); 11 is what makes that safe, because the keystore only
    ever holds leaves of real addresses.
12. **The commitment opens to exactly what is shown**: a note of the public owner, value, token and
    label. Its metadata is free. (R2)
13. **Same spend identifier as a transact of that note.** (R3)
14. **Honest ragequits can be proved** (R4): the owner's leaf in a keystore tree at most 18 deep
    with no zero node; owner and token below 2^160; value below 2^128; standard metadata; keys,
    secret and label non-zero.

Proved from these for any hash function: the outputs the pool acts on are determined by the
private values together with the public token, value, owner and label; within one proof different
identifiers mean different notes; two deposits never share a label unless two named values
collide under Poseidon. **One spend identifier per note** follows from 3, 6, 11 and 13 only
together with the keystore keeping one nullifying key per account for ever (see the first point
under "does not promise").

Who can take a note? Only someone who holds both keys registered for the account and the note's
secret (3, 4, 6, 11). The claims below are about the pool's totals, not about one user's note.

## Over any sequence of deposits, transacts and ragequits the pool executes

Proved in Lean, for any hash function and any circuits that satisfy 1 to 13.

- **Per token: the pool never pays out more than was paid in**, unless two different hash
  computations that the sequence itself names give the same output. Rests on 1, 3, 4, 6, 7, 9, 11,
  12, 13 and the contract checks below. It does not need 5 or 8.
- **Per label: no deposit is charged more than its own value**, with the same exception. A
  transact charges each label what its spent notes lose under it; a ragequit charges the label it
  shows. Rests on the same, plus 8.
- **A transact charges only approved labels.** This one is about a single proof: a label that a
  transact charges is on every list whose tree has the approved-set root shown, unless one of the
  three Merkle-path coincidences below happens against that list. Rests on 5.

Read together, the last two say: value under a label the provider never approved, or has removed,
can leave the pool only by ragequit. That sentence is a reading of the two claims; it is not itself a Lean
theorem. That a ragequit pays the owner rests on 11 and the contract (PV:208,232-234).

The repo carries 11 wrong circuits, each dropping one guarantee, each with a concrete sequence on
which one of the three claims fails (`PPStatement/Mutants.lean`): nine break the per-token claim,
dropping 8 breaks the per-label claim, dropping 5 breaks the third. They use a simple stand-in
hash, not Poseidon: they show that the claims need each guarantee, they are not attacks on the
real system. No claim over sequences needs "every new note carries a spent note's label" (T7).

## What a Merkle path buys

A path to the root of a tree shows the value is a leaf of that tree, unless one of three Poseidon
coincidences between named values happens: the value equals an inner node; a pair on the path
hashes to a leaf; two different pairs hash to the same value. In v2 every leaf is a Poseidon output
of another width than a node, so all three are collisions. "Approved" means only: on the list
behind the latest root the provider posted. The contract never checks the list (`ASPRegistry.sol`).

## What is assumed about the contracts (full list: `properties.md`, `ASSUMPTIONS.md`)

- Each public value is below the field size (the verifier contracts, checked by the comparison with
  the deployed verifiers; see `match/REPORT.md`). Token ids are below 2^160 (PL:89,166,221).
- A spend identifier is used once, across transact and ragequit; a commitment is recorded once
  (PV:121-122, 164-175, 212-220).
- The state root is one of the pool's recent roots; the keystore root is current or was replaced
  within the liveness window; the approved-set root is the latest (PV:354-356; KS:181-187,226-240).
- The keystore registers each account once and never changes its nullifying-key hash (KS:202-216,
  101-119).
- A ragequit is sent by the owner shown, for a recorded commitment and a non-zero value
  (PV:208-218). A transact that pays nothing names token 0 (PV:183-189).
- A transact proof goes to the verifier for its size (`TransactVerifierRouter.sol:88-93`). That
  verifiers exist only for 1x1 to 5x5 is a fact of the deployment; the admin can register others.
- Tokens move exactly the stated amounts: no fee-on-transfer or rebasing token (not enforced).
- The contracts' tree code computes the tree used here (insertion proved against a Lean
  transcription; `insertMany` and `update` assumed). The block time is never 0 (the pool stores
  it to mark a commitment recorded or an identifier spent; not enforced).
- The circuits, the contracts and the SDK use the same Poseidon.

## What a valid proof does not promise

- **That nothing changes if the admin acts.** The spend identifier depends on the note and on a
  key that the keystore fixes; the note itself does not commit to that key. The role that can
  point the pool at another keystore (PV:265-270) or upgrade it could let an account register a
  second key and spend its spent notes again. The same role can replace the verifiers
  (PV:273-286; `TransactVerifierRouter.sol:30-36`), the approved-set registry (PV:257-262), the
  tree caps and the contracts' code. All claims assume none of this happens.
- **That a proof that exists can be executed.** A ragequit, the exit of last resort, also needs
  room in the state tree (PV:224; the cap is an admin setting, PV:289-295) and a keystore root the
  keystore still accepts. Deposit and transact stop while the pool is paused; ragequit does not
  (PV:100,141,206). An account registered with another kind of key policy than the direct key can
  neither transact nor ragequit until it updates the policy (KS:101-119, 202-209).
- **That recipient and fee cannot be swapped on a pending proof.** No guarantee above mentions
  the context, for deposit or transact: whether a set of constraints can be satisfied never depends
  on a value that is only carried along. The binding rests on the contract's context check
  (PV:104-108, 143-149), on a check of every deployed verifier by the comparison in `match/`
  (see `match/REPORT.md`), and on a property of Groth16 beyond the usual one. Not proved by this work.
- **Anything that names the chain or the pool.** No public value and neither context contains a
  chain id or pool address, and the pool has one address on seven chains. No replay that pays a
  non-owner was found while the statement was written.
- That a revoked key stops working at once: an old keystore root stays valid for the liveness
  window, which the admin sets without a bound (KS:130-135, 226-240).
- That a ragequit's note is in the tree: the contract checks only that the commitment was recorded.
- That values of 2^128 or more can be spent, or that a deposit proof refuses them. The contract
  accepts any deposit value and bounds only the token (PL:89); no source states a value bound;
  2^128 is the statement's choice for "honest". Such a deposit cannot hurt the pool's totals (7 counts whole
  numbers); it may strand the depositor's own note. If a circuit needed a bound below 2^128, real
  deposits could be spendable only by ragequit; items 2, 10 and 14 rule that out for the circuits proved here.
- That the transaction succeeds, privacy, the real token balances, Groth16 and the trusted setup,
  the Solidity contracts, Keccak, the Stellar side.

## Choices made in the statement

1. **One owner per proof.** All spent notes of a transact have one owner, one key pair and one
   keystore path, which is how the SDK builds the proof.
2. **The label rule (8) is required.** The project's own invariant list and the documentation
   state it, and the per-label claim needs it. A circuit that did not enforce it would fail the
   proof.
3. **"Honest" (2, 10, 14) means values below 2^128**, a fixed number, so that a small bound in a
   circuit cannot pass unnoticed. Sizes are the 25 deployed ones.
4. **The sequence claims** are proved on a model of the contracts' checks. A model of the
   contracts' storage is tied to them: every run of the storage model is a sequence the claims
   cover, so the per-token claim is proved for it too (`PPStatement/StorageRefines.lean`).
