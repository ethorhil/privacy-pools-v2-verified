import PPStatement.Basic
import PPStatement.Tree

/-!
# The property list, in Lean

One section per proof kind. Each property is a proposition over an abstract relation
`DAccepts` / `TAccepts` / `RAccepts`: "the circuit's constraints are satisfied by an assignment
whose public signals are `pub` and whose private inputs mean `w`". The witness is explicit, as in
v1, so every property can be evaluated on one assignment and every exception names its values.

The numbering (D1, T1, R1, X1, …) is the numbering of `properties.md`, which gives for each
property the plain-English sentence, what it rules out, who must guarantee it, and its source.

Paths: as in `Basic.lean`. `PV` = `contracts/src/contracts/PoolVault.sol`,
`PL` = `contracts/src/libraries/ProofLibV2.sol`, `TVR` =
`contracts/src/abstracts/TransactVerifierRouter.sol`, `WPS` =
`core-sdk/src/services/WitnessPreparationService.ts`, `TO` =
`core-sdk/src/services/poolSessions/TransactOrchestrator.ts`.
-/

namespace PPStatement

open scoped BigOperators

variable (H : Hashes)

/-! ## Honest-direction bounds, chosen by the statement -/

/-- Honest values are below `2^128` (the statement's choice, as for v1). The sources state no
bound (`STATEMENT.md`, "What a valid proof does not promise"). -/
def VALUE_BOUND : ℕ := 2 ^ 128

/-- Honest timestamps are block times, below `2^64` (the statement's choice, added after an
outside review). The pool hashes `block.timestamp` into every note leaf
(`PV:124,167`); no source states a bound, and no chain reaches `2^64` seconds. -/
def TIMESTAMP_BOUND : ℕ := 2 ^ 64

/-- The SDK's maximal tree depths: it pads sibling lists to these lengths
(`core-sdk/src/constant/WitnessPreparationService.ts:21,27,33`; `WPS:207-226`). -/
def KEYSTORE_MAX_DEPTH : ℕ := 18
def STATE_MAX_DEPTH : ℕ := 22
def ASSOCIATION_SET_MAX_DEPTH : ℕ := 18

/-! ## Deposit proof -/

/-- The four public signals, `PL:20-25,77-106`. -/
structure DepositPublic where
  /-- `[0]` the commitment the pool records and inserts as a leaf (`PV:121-126`). -/
  commitment : F
  /-- `[1]` the token; the pool requires `< 2^160` (`PL:87-91`) and takes this token
  (`PV:110-119`). -/
  tokenId : F
  /-- `[2]` the amount the pool takes in (`PV:111,114-119`). -/
  value : F
  /-- `[3]` the pool checks `= keccak256(abi.encode(noteData)) mod r` (`PV:104-108`). -/
  context : F

def DepositPublic.ofSignals (s : Fin 4 → F) : DepositPublic := ⟨s 0, s 1, s 2, s 3⟩

/-- The private inputs of a deposit, as the SDK hands them to the prover (`WPS:81-98`):
the note address hash and the deposit secret. -/
structure DepositWitness where
  addrHash : F
  depositSecret : F

/-- The precommitment of the deposited note: the witness's address hash, the public token and
value, standard metadata. -/
def DepositWitness.pre (w : DepositWitness) (token value : F) : F :=
  precommitment H w.addrHash token value METADATA_STANDARD

/-- The label of the deposited note, `Poseidon(precommitment, depositSecret)`. -/
def DepositWitness.label (w : DepositWitness) (token value : F) : F :=
  depositLabel H (w.pre H token value) w.depositSecret

/-- The commitment of the deposited note. -/
def DepositWitness.commitment (w : DepositWitness) (token value : F) : F :=
  commitmentOf H (w.pre H token value) (w.label H token value)

section Deposit

variable (DAccepts : DepositPublic → DepositWitness → Prop)

/-- D1. The commitment the pool records is a note of exactly the token and amount the pool took
in, with standard metadata, and with the label derived from that note and a secret. Rules out a
deposit note worth more than was paid, or in another token, and a deposit that picks its own
label (for instance a label the ASP has already approved for someone else: X2). -/
def D1_DepositNote : Prop :=
  ∀ pub w, DAccepts pub w → pub.commitment = w.commitment H pub.tokenId pub.value

/-- D2. An honest depositor can always prove: for any address hash, deposit secret, context,
token below `2^160` and value below `VALUE_BOUND`, the circuit accepts. Rules out a deposit
circuit no honest user can satisfy. -/
def D2_DepositComplete : Prop :=
  ∀ (ah ds token value ctx : F),
    token.val < ADDRESS_BOUND → value.val < VALUE_BOUND → ah ≠ 0 → ds ≠ 0 →
    DAccepts ⟨(⟨ah, ds⟩ : DepositWitness).commitment H token value, token, value, ctx⟩ ⟨ah, ds⟩

end Deposit

/-! ## Transact proof, for any number `n` of notes spent and `m` created -/

/-- The public signals of an `n`-in, `m`-out transact proof, in the verifier's order
(`TVR:94-104`; the SDK reads them back in the same order, `TO:864-893`). -/
structure TransactPublic (n m : ℕ) where
  /-- `[0, n)` spend identifiers; the pool marks each spent, refusing a repeat (`PV:170-175`). -/
  nullifierHashes : Fin n → F
  /-- `[n, n+m)` new commitments; the pool records and inserts each, refusing a repeat
  (`PV:164-168`). -/
  outputCommitments : Fin m → F
  /-- `[n+m]` a state root; the pool checks it is one of its recent roots (`PV:354`). -/
  stateRoot : F
  /-- `[n+m+1]` a keystore root; the pool checks the keystore knows it (`PV:355`). -/
  keystoreRoot : F
  /-- `[n+m+2]` the association-set root; the pool checks it is the latest (`PV:356`). -/
  aspRoot : F
  /-- `[n+m+3]` the amount the pool pays to the caller (`PV:183-186`). -/
  amountOut : F
  /-- `[n+m+4]` the token paid; must be `0` if nothing is paid (`PV:184-189`; `PL:164-168`). -/
  tokenIdOut : F
  /-- `[n+m+5]` the pool checks `= keccak256(abi.encode(transactParams, noteData)) mod r`,
  binding the processor (the caller) and its data (`PV:143-149`). -/
  context : F

/-- Read the verifier's signal array (`TVR:104`). -/
def TransactPublic.ofSignals (n m : ℕ) (s : Fin (n + m + 6) → F) : TransactPublic n m where
  nullifierHashes i := s ⟨i.1, by have := i.2; omega⟩
  outputCommitments j := s ⟨n + j.1, by have := j.2; omega⟩
  stateRoot := s ⟨n + m, by omega⟩
  keystoreRoot := s ⟨n + m + 1, by omega⟩
  aspRoot := s ⟨n + m + 2, by omega⟩
  amountOut := s ⟨n + m + 3, by omega⟩
  tokenIdOut := s ⟨n + m + 4, by omega⟩
  context := s ⟨n + m + 5, by omega⟩

/-- A note spent by a transact proof, by meaning (`WPS:169-190,213-228`). Each note has its own
`token` field here; the SDK passes one token for all (`WPS:216`), which is the special case where
all are equal. Paths are lists of hashing steps (`Tree.lean`). -/
structure InputNote where
  secret : F
  value : F
  token : F
  label : F
  /-- The creation time the pool hashed into the note's leaf (`PV:124,167`). -/
  timestamp : F
  /-- From the note's commitment leaf up to the state root. -/
  statePath : List (Step F)
  /-- From the label hash up to the association-set root. -/
  aspPath : List (Step F)

/-- A note created by a transact proof (`WPS:230-233`): the recipient's address hash, the token,
the value, the label. -/
structure OutputNote where
  addrHash : F
  token : F
  value : F
  label : F

/-- The private inputs of a transact proof, by meaning (`WPS:193-234`): one owner with both
private keys and a keystore path, the notes spent, the notes created. -/
structure TransactWitness (n m : ℕ) where
  owner : F
  nullifyingKey : F
  revocableKey : F
  keystorePath : List (Step F)
  inputs : Fin n → InputNote
  outputs : Fin m → OutputNote

namespace TransactWitness

variable {H} {n m : ℕ} (w : TransactWitness n m)

/-- The owner's keystore leaf. -/
def ownerLeaf (H : Hashes) : F :=
  keystoreLeaf H w.owner (nullifyingKeyHash H w.nullifyingKey) (authDigest H w.revocableKey)

/-- The commitment of spent note `i`: addressed to the owner, standard metadata. -/
def inCommitment (H : Hashes) (i : Fin n) : F :=
  noteCommitment H (noteAddressHash H w.owner (w.inputs i).secret) (w.inputs i).token
    (w.inputs i).value METADATA_STANDARD (w.inputs i).label

/-- The commitment of created note `j`. -/
def outCommitment (H : Hashes) (j : Fin m) : F :=
  noteCommitment H (w.outputs j).addrHash (w.outputs j).token (w.outputs j).value
    METADATA_STANDARD (w.outputs j).label

/-- Total value spent in token `τ`, as an integer. -/
def inSum (τ : F) : ℕ := ∑ i, if (w.inputs i).token = τ then (w.inputs i).value.val else 0

/-- Total value created in token `τ`, as an integer. -/
def outSum (τ : F) : ℕ := ∑ j, if (w.outputs j).token = τ then (w.outputs j).value.val else 0

/-- Value spent in token `τ` under label `ℓ`. -/
def inSumL (τ ℓ : F) : ℕ :=
  ∑ i, if (w.inputs i).token = τ ∧ (w.inputs i).label = ℓ then (w.inputs i).value.val else 0

/-- Value created in token `τ` under label `ℓ`. -/
def outSumL (τ ℓ : F) : ℕ :=
  ∑ j, if (w.outputs j).token = τ ∧ (w.outputs j).label = ℓ then (w.outputs j).value.val else 0

/-- The same witness with other Merkle paths. -/
def withPaths (kp : List (Step F)) (sp ap : Fin n → List (Step F)) : TransactWitness n m :=
  { w with
    keystorePath := kp
    inputs := fun i => { w.inputs i with statePath := sp i, aspPath := ap i } }

end TransactWitness

/-- The deployed transact sizes: 1 to 5 notes spent, 1 to 5 created. The SDK's bounds
(`core-sdk/src/constant/ProofService.ts:1-4`), the 25 verifiers the deploy registers
(`contracts/script/helpers/AllTransactVerifiers.sol:7-27`), and the router's refusal of a zero
size (K11). Every transact property is claimed for these sizes only. -/
abbrev DeployedSize (n m : ℕ) : Prop := 1 ≤ n ∧ n ≤ 5 ∧ 1 ≤ m ∧ m ≤ 5

section Transact

variable (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)

/-- T1. The spender is a registered account: the owner's keystore leaf, built from the owner's
address, the hash of the nullifying key the witness uses, and the direct-key digest of the
revocable key the witness knows, hashes up to the public keystore root. Rules out spending
without the account's current keys, and spending with a nullifying key other than the registered
one (which would give a second spend identifier: X1). -/
def T1_Authorised : Prop :=
  ∀ n m pub w, DeployedSize n m → TAccepts n m pub w →
    climb H.h2 (w.ownerLeaf H) w.keystorePath = pub.keystoreRoot

/-- T2. Every spent note belongs to the authorised owner and is in the pool's state: its
commitment, built from the owner's address and a secret, its token, value, label and standard
metadata, sits in a commitment-tagged leaf that hashes up to the public state root. Rules out
spending a note that was never created, a note of another owner, a note opened with another
value, token or label than it was created with, and a nullifier leaf used as a note. -/
def T2_NotesInState : Prop :=
  ∀ n m pub w, DeployedSize n m → TAccepts n m pub w → ∀ i : Fin n,
    climb H.h2 (commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp)
      (w.inputs i).statePath = pub.stateRoot

/-- T3. Every spent note's label is in the approved set: the hash of the label hashes up to the
public association-set root. Rules out spending value whose deposit the ASP has not approved, or
has since removed. -/
def T3_LabelsApproved : Prop :=
  ∀ n m pub w, DeployedSize n m → TAccepts n m pub w → ∀ i : Fin n,
    climb H.h2 (labelHash H (w.inputs i).label) (w.inputs i).aspPath = pub.aspRoot

/-- T4. Each published spend identifier is the hash of the owner's nullifying key and the spent
note's commitment, in input order. Rules out spending a note under an identifier of the
prover's choice, and so (with the pool's spent set and X1) spending it twice. -/
def T4_Nullifiers : Prop :=
  ∀ n m pub w, DeployedSize n m → TAccepts n m pub w → ∀ i : Fin n,
    pub.nullifierHashes i = nullifierHash H w.nullifyingKey (w.inCommitment H i)

/-- T5. Value is conserved per token, as integers: for every token, the value spent equals the
value created plus what is paid out in that token. Rules out creating value, paying out more
than was spent, paying out in a token that was not spent (cross-token theft), and every
wrap-around of field arithmetic (each side is a sum of canonical integers, so no value can be
negative). -/
def T5_Conservation : Prop :=
  ∀ n m pub w, DeployedSize n m → TAccepts n m pub w → ∀ τ : F,
    w.inSum τ = w.outSum τ + (if pub.tokenIdOut = τ then pub.amountOut.val else 0)

/-- T6. Value never moves to another label: for every token and label, the value created under
that label is at most the value spent under it. Rules out moving value from a label the ASP may
later remove to a label it keeps (laundering by relabelling), and creating value under a label
that funded nothing. -/
def T6_LabelFlow : Prop :=
  ∀ n m pub w, DeployedSize n m → TAccepts n m pub w →
    ∀ τ ℓ : F, w.outSumL τ ℓ ≤ w.inSumL τ ℓ

/-- T7. Every created note carries the label of one of the spent notes. Given T6 this adds only
zero-value notes: it rules out a note whose label names no deposit it descends from. -/
def T7_LabelsInherited : Prop :=
  ∀ n m pub w, DeployedSize n m → TAccepts n m pub w → ∀ j : Fin m, ∃ i : Fin n,
    (w.outputs j).label = (w.inputs i).label

/-- T8. Every published new commitment is a well-formed note with standard metadata, built from
the address hash, token, value and label the witness gives for it, in output order. Rules out a
new commitment whose value or token is not the one counted in T5 and T6, and so a note worth
more than accounted. -/
def T8_OutputsWellFormed : Prop :=
  ∀ n m pub w, DeployedSize n m → TAccepts n m pub w → ∀ j : Fin m,
    pub.outputCommitments j = w.outCommitment H j

/-- Soundness of the transact circuit: T1 to T8. Nothing is said of `context`: it is bound by the
contract and the proof system (assumptions K5, S3 in `properties.md`). -/
structure TransactSound : Prop where
  t1 : T1_Authorised H TAccepts
  t2 : T2_NotesInState H TAccepts
  t3 : T3_LabelsApproved H TAccepts
  t4 : T4_Nullifiers H TAccepts
  t5 : T5_Conservation TAccepts
  t6 : T6_LabelFlow TAccepts
  t7 : T7_LabelsInherited TAccepts
  t8 : T8_OutputsWellFormed H TAccepts

/-- What an honest transact looks like (`properties.md`, T10).
`K`, `S`, `A`: the keystore, state and association-set leaf lists; `w` the witness (its paths
are ignored); `τ` the one token of the step. -/
structure TransactHonest {n m : ℕ} (K S A : List F) (w : TransactWitness n m)
    (τ amountOut tokenIdOut : F) : Prop where
  sizes : DeployedSize n m
  keystore : w.ownerLeaf H ∈ K ∧ NoZeroNode H.h2 K ∧ imtDepth K.length ≤ KEYSTORE_MAX_DEPTH
  state : (∀ i, commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp ∈ S) ∧
    NoZeroNode H.h2 S ∧ imtDepth S.length ≤ STATE_MAX_DEPTH
  asp : (∀ i, labelHash H (w.inputs i).label ∈ A) ∧ NoZeroNode H.h2 A ∧
    imtDepth A.length ≤ ASSOCIATION_SET_MAX_DEPTH
  oneToken : (∀ i, (w.inputs i).token = τ) ∧ (∀ j, (w.outputs j).token = τ) ∧
    τ.val < ADDRESS_BOUND
  bounds : (∀ i, (w.inputs i).value.val < VALUE_BOUND) ∧ (∀ j, (w.outputs j).value.val < VALUE_BOUND)
    ∧ w.inSum τ < VALUE_BOUND
  times : ∀ i, (w.inputs i).timestamp.val < TIMESTAMP_BOUND
  balance : w.inSum τ = w.outSum τ + amountOut.val
  labels : (∀ ℓ, w.outSumL τ ℓ ≤ w.inSumL τ ℓ) ∧ (∀ j, ∃ i, (w.outputs j).label = (w.inputs i).label)
  payout : (amountOut = 0 ∧ tokenIdOut = 0) ∨ (amountOut ≠ 0 ∧ tokenIdOut = τ)
  distinct : Function.Injective (w.inCommitment H)
  nonzero : w.owner ≠ 0 ∧ w.owner.val < ADDRESS_BOUND ∧ w.nullifyingKey ≠ 0 ∧
    w.revocableKey ≠ 0 ∧ (∀ i, (w.inputs i).secret ≠ 0 ∧ (w.inputs i).label ≠ 0)

/-- T10. An honest user can always transact: for trees and a witness meeting `TransactHonest`,
and any context, the circuit accepts the public values made of the spend identifiers of the
spent notes, the commitments of the new notes, the three roots, the amount, the token and the
context, with some Merkle paths. Rules out a circuit that refuses honest spends. -/
def T10_TransactComplete : Prop :=
  ∀ (n m : ℕ) (K S A : List F) (RK R RA : F) (w : TransactWitness n m)
    (τ amountOut tokenIdOut ctx : F),
    imtRoot H.h2 K = some RK → imtRoot H.h2 S = some R → imtRoot H.h2 A = some RA →
    TransactHonest H K S A w τ amountOut tokenIdOut →
    ∃ kp sp ap, TAccepts n m
      ⟨fun i => nullifierHash H w.nullifyingKey (w.inCommitment H i), w.outCommitment H,
        R, RK, RA, amountOut, tokenIdOut, ctx⟩
      (w.withPaths kp sp ap)

end Transact

/-! ## Ragequit proof -/

/-- The seven public signals, `PL:44-49,181-230`. -/
structure RagequitPublic where
  /-- `[0]` the spend identifier the pool marks spent (`PV:212-220`). -/
  nullifierHash : F
  /-- `[1]` the commitment; the pool checks it was created (`PV:210`). -/
  commitment : F
  /-- `[2]` a keystore root; the pool checks the keystore knows it (`PV:214`). -/
  keystoreRoot : F
  /-- `[3]` the owner; the pool requires the caller to be `address(uint160(owner))` and pays the
  caller (`PV:208,234`; `PL:205-207`, no canonical check). -/
  owner : F
  /-- `[4]` the amount paid out; must be non-zero (`PV:209,232-234`). -/
  value : F
  /-- `[5]` the token paid out; `< 2^160` (`PL:219-223`). -/
  tokenId : F
  /-- `[6]` the note's label; only emitted (`PV:242`). -/
  label : F

def RagequitPublic.ofSignals (s : Fin 7 → F) : RagequitPublic :=
  ⟨s 0, s 1, s 2, s 3, s 4, s 5, s 6⟩

/-- The private inputs of a ragequit (`WPS:292-311`). -/
structure RagequitWitness where
  secret : F
  metadata : F
  nullifyingKey : F
  revocableKey : F
  keystorePath : List (Step F)

section Ragequit

variable (RAccepts : RagequitPublic → RagequitWitness → Prop)

/-- R1. The public owner is a registered account whose current keys the prover holds: the owner's
keystore leaf, built from the hash of the nullifying key and the direct-key digest of the
revocable key in the witness, hashes up to the public keystore root. Rules out a ragequit by
someone who is not the note's registered owner, and (with X1) a ragequit under a second spend
identifier. -/
def R1_Authorised : Prop :=
  ∀ pub w, RAccepts pub w →
    climb H.h2 (keystoreLeaf H pub.owner (nullifyingKeyHash H w.nullifyingKey)
      (authDigest H w.revocableKey)) w.keystorePath = pub.keystoreRoot

/-- R2. The public commitment is a note of the public owner, with exactly the public value, token
and label. Rules out a ragequit that pays out more than the note holds, pays another token,
reports another label, or exits a note addressed to someone else. -/
def R2_NoteOpens : Prop :=
  ∀ pub w, RAccepts pub w →
    pub.commitment = noteCommitment H (noteAddressHash H pub.owner w.secret) pub.tokenId
      pub.value w.metadata pub.label

/-- R3. The published spend identifier is the hash of the owner's nullifying key and the
commitment: the same identifier a transact of that note publishes. Rules out exiting a note that
was already spent, or spending one that was exited. -/
def R3_Nullifier : Prop :=
  ∀ pub w, RAccepts pub w → pub.nullifierHash = nullifierHash H w.nullifyingKey pub.commitment

structure RagequitSound : Prop where
  r1 : R1_Authorised H RAccepts
  r2 : R2_NoteOpens H RAccepts
  r3 : R3_Nullifier H RAccepts

/-- R4. An honest owner can always ragequit a note: for a keystore tree holding the owner's leaf
and a note of the owner with standard metadata, the circuit accepts. Rules out a circuit that
traps an owner's funds. -/
def R4_RagequitComplete : Prop :=
  ∀ (K : List F) (RK owner nk rk s value token label : F),
    imtRoot H.h2 K = some RK →
    keystoreLeaf H owner (nullifyingKeyHash H nk) (authDigest H rk) ∈ K →
    NoZeroNode H.h2 K → imtDepth K.length ≤ KEYSTORE_MAX_DEPTH →
    owner.val < ADDRESS_BOUND → token.val < ADDRESS_BOUND → value.val < VALUE_BOUND →
    owner ≠ 0 → nk ≠ 0 → rk ≠ 0 → s ≠ 0 → label ≠ 0 →
    let c := noteCommitment H (noteAddressHash H owner s) token value METADATA_STANDARD label
    ∃ kp, RAccepts ⟨nullifierHash H nk c, c, RK, owner, value, token, label⟩
      ⟨s, METADATA_STANDARD, nk, rk, kp⟩

end Ragequit

/-! ## Derived: proved here for every hash and every relation -/

section Derived

variable {H}

/-- T9 (derived from T4). Within one proof, distinct spend identifiers mean distinct spent notes.
The pool refuses a repeated identifier in one call (`PV:170-175`), so every accepted transact
spends each note at most once. -/
theorem T9_distinctNotes {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    (h4 : T4_Nullifiers H TAccepts) {n m : ℕ} {pub : TransactPublic n m} {w : TransactWitness n m}
    (hs : DeployedSize n m) (ha : TAccepts n m pub w) {i j : Fin n}
    (hne : pub.nullifierHashes i ≠ pub.nullifierHashes j) :
    w.inCommitment H i ≠ w.inCommitment H j := by
  intro hc
  apply hne
  rw [h4 n m pub w hs ha i, h4 n m pub w hs ha j, hc]

/-- T11 (derived from T4, T8). The outputs the pool acts on, the spend identifiers and the new
commitments, are determined by the witness alone. -/
theorem T11_outputsDetermined
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    (h4 : T4_Nullifiers H TAccepts) (h8 : T8_OutputsWellFormed H TAccepts) {n m : ℕ}
    {pub pub' : TransactPublic n m} {w : TransactWitness n m} (hs : DeployedSize n m)
    (ha : TAccepts n m pub w) (ha' : TAccepts n m pub' w) :
    pub.nullifierHashes = pub'.nullifierHashes ∧ pub.outputCommitments = pub'.outputCommitments := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · rw [h4 n m pub w hs ha i, h4 n m pub' w hs ha' i]
  · rw [h8 n m pub w hs ha j, h8 n m pub' w hs ha' j]

/-- D3 (derived from D1). The deposit commitment is determined by the witness and the public
token and value. -/
theorem D3_outputDetermined {DAccepts : DepositPublic → DepositWitness → Prop}
    (h1 : D1_DepositNote H DAccepts) {pub pub' : DepositPublic} {w : DepositWitness}
    (ha : DAccepts pub w) (ha' : DAccepts pub' w) (ht : pub.tokenId = pub'.tokenId)
    (hv : pub.value = pub'.value) : pub.commitment = pub'.commitment := by
  rw [h1 pub w ha, h1 pub' w ha', ht, hv]

/-- R5 (derived from R2, R3). The commitment and spend identifier of a ragequit are determined by
the witness and the public owner, value, token and label. -/
theorem R5_outputsDetermined {RAccepts : RagequitPublic → RagequitWitness → Prop}
    (h2 : R2_NoteOpens H RAccepts) (h3 : R3_Nullifier H RAccepts) {pub pub' : RagequitPublic}
    {w : RagequitWitness} (ha : RAccepts pub w) (ha' : RAccepts pub' w)
    (ho : pub.owner = pub'.owner) (hv : pub.value = pub'.value) (ht : pub.tokenId = pub'.tokenId)
    (hl : pub.label = pub'.label) :
    pub.commitment = pub'.commitment ∧ pub.nullifierHash = pub'.nullifierHash := by
  have hc : pub.commitment = pub'.commitment := by
    rw [h2 pub w ha, h2 pub' w ha', ho, hv, ht, hl]
  exact ⟨hc, by rw [h3 pub w ha, h3 pub' w ha', hc]⟩

/-- An opening of a commitment: owner, secret, token, value, metadata, label. -/
structure Opening where
  owner : F
  secret : F
  token : F
  value : F
  metadata : F
  label : F

/-- The commitment an opening gives. -/
def Opening.commit (H : Hashes) (o : Opening) : F :=
  noteCommitment H (noteAddressHash H o.owner o.secret) o.token o.value o.metadata o.label

/-- Two different openings of one commitment: a collision of the two-input or four-input
Poseidon between the named values. -/
def OpeningsCollide (H : Hashes) (o o' : Opening) : Prop := o ≠ o' ∧ o.commit H = o'.commit H

/-- X1 (derived from T4, R3 and the keystore assumption K7). Two spends of one commitment, by
transact or ragequit, publish the same spend identifier, unless the two spends open the
commitment differently, or two different nullifying keys have the same hash. The hypotheses
`hk`, `hk'` say that each spend's nullifying key hashes to the one the keystore holds for that
spend's owner (`nkOf`); T1/R1 with K7 deliver them. Rules out spending one note twice. -/
theorem X1_oneIdentifierPerNote (nkOf : F → F) (o o' : Opening) (nk nk' : F)
    (hk : H.h1 nk = nkOf o.owner) (hk' : H.h1 nk' = nkOf o'.owner)
    (hc : o.commit H = o'.commit H) :
    nullifierHash H nk (o.commit H) = nullifierHash H nk' (o'.commit H) ∨
    OpeningsCollide H o o' ∨ (nk ≠ nk' ∧ H.h1 nk = H.h1 nk') := by
  by_cases ho : o = o'
  · subst ho
    by_cases hn : nk = nk'
    · subst hn; exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hn, by rw [hk, hk']⟩)
  · exact Or.inr (Or.inl ⟨ho, hc⟩)

/-- X2 (derived from D1). Two deposits with the same label have the same commitment, unless the
two-input Poseidon collides on the named values. The pool refuses a repeated commitment
(`PV:121`), so every accepted deposit gets a label no earlier deposit has: a depositor cannot
reuse a label the ASP approved for another deposit. -/
theorem X2_freshDepositLabel (p ds p' ds' : F) (hl : depositLabel H p ds = depositLabel H p' ds') :
    commitmentOf H p (depositLabel H p ds) = commitmentOf H p' (depositLabel H p' ds') ∨
    ((p, ds) ≠ (p', ds') ∧ H.h2 p ds = H.h2 p' ds') := by
  by_cases h : (p, ds) = (p', ds')
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl rfl
  · exact Or.inr ⟨h, hl⟩

end Derived

end PPStatement
