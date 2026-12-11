import PPStatement.Properties

/-!
# Over sequences of operations: the pool never pays out more than was paid in

Property P1 of `properties.md`. In plain words: **over any sequence of deposits, transacts and
ragequits that the pool executes, for every token, the pool has paid out at most what was paid
in, unless two different hash computations named in the sequence gave the same output.**

This file states the property. `ConservationProof.lean` proves `P1_FromProperties`: D1, T1, T2,
T4, T5, T8, R1 to R3 and the contract checks below imply it, for every hash. Not needed for it:
T3, T6, T7 (they concern the ASP, not the amount).

The model is minimal on purpose, so that a more detailed model of the contracts can be mapped
onto it (`Storage.lean`, `StorageRefines.lean`): a
trace is a list of calls that succeeded, each with its public values, the witness the prover used
(S5a: an accepted proof comes from a satisfying assignment), the block timestamp, and for spends
the keystore's leaves at that time. What the contract checks before it executes a call is
`CallChecks`, each conjunct with its source.
-/

namespace PPStatement

variable (H : Hashes)

/-- One call that the pool executed.
* `deposit`: `PoolVault.deposit` (`PV:97-134`), reached through `Entrypoint.deposit`.
* `transact`: `PoolVault.transact` (`PV:137-203`), any size `n`, `m`.
* `ragequit`: `PoolVault.ragequit` (`PV:206-244`).
`ts` is `block.timestamp`. `kl` lists the keystore's leaves at the time of the call as pairs
(account, auth digest); the leaf of a pair is built with the account's registered nullifying-key
hash (`ksLeaf`, assumption K7). -/
inductive Call where
  | deposit (pub : DepositPublic) (w : DepositWitness) (ts : F)
  | transact (n m : ℕ) (pub : TransactPublic n m) (w : TransactWitness n m) (ts : F)
      (kl : List (F × F))
  | ragequit (pub : RagequitPublic) (w : RagequitWitness) (ts : F) (kl : List (F × F))

/-- The keystore leaf of account `a` with auth digest `d`, given the registry `nkOf` of
nullifying-key hashes. `Keystore.sol:202-216,108-112`. -/
def ksLeaf (nkOf : F → F) (ad : F × F) : F := keystoreLeaf H ad.1 (nkOf ad.1) ad.2

/-- Commitments a call records (`PV:121-122,164-168`). -/
def Call.created : Call → List F
  | .deposit pub _ _ => [pub.commitment]
  | .transact _ _ pub _ _ _ => List.ofFn pub.outputCommitments
  | .ragequit .. => []

/-- Spend identifiers a call marks spent (`PV:170-175,220`). -/
def Call.spent : Call → List F
  | .deposit .. => []
  | .transact _ _ pub _ _ _ => List.ofFn pub.nullifierHashes
  | .ragequit pub _ _ _ => [pub.nullifierHash]

/-- State-tree leaves a call appends, in order (`PV:124-126,164-178,223-225`). -/
def Call.leaves : Call → List F
  | .deposit pub _ ts => [commitmentLeaf H pub.commitment ts]
  | .transact _ _ pub _ ts _ =>
      (List.ofFn pub.outputCommitments).map (fun c => commitmentLeaf H c ts) ++
      (List.ofFn pub.nullifierHashes).map (fun nh => nullifierLeaf H nh ts)
  | .ragequit pub _ ts _ => [nullifierLeaf H pub.nullifierHash ts]

def createdIn (tr : List Call) : List F := tr.flatMap Call.created
def spentIn (tr : List Call) : List F := tr.flatMap Call.spent
def leavesOf (tr : List Call) : List F := tr.flatMap (Call.leaves H)

/-- What the contract checks before it executes `c` after the calls `pre`. -/
def CallChecks (nkOf : F → F) (pre : List Call) : Call → Prop
  | .deposit pub _ _ =>
      -- K3: new commitment (`PV:121`); K1: canonical token (`PL:87-91`)
      pub.commitment ∉ createdIn pre ∧ pub.tokenId.val < ADDRESS_BOUND
  | .transact n m pub _ _ kl =>
      -- K11: a verifier exists only for the deployed sizes (`TVR:52,88-93`;
      -- `contracts/script/helpers/AllTransactVerifiers.sol:7-27`)
      DeployedSize n m ∧
      -- K3: new commitments, none repeated within the call (`PV:164-168`)
      (List.ofFn pub.outputCommitments).Nodup ∧
      (∀ j, pub.outputCommitments j ∉ createdIn pre) ∧
      -- K2: unspent identifiers, none repeated within the call (`PV:170-175`)
      (List.ofFn pub.nullifierHashes).Nodup ∧
      (∀ i, pub.nullifierHashes i ∉ spentIn pre) ∧
      -- K4: a root the pool had; every root it stores is the root of a prefix of its leaves
      -- (`PV:354`; `RootBufferUpgradeable.sol:64-96`; S4)
      (∃ S, S <+: leavesOf H pre ∧ imtRoot H.h2 S = some pub.stateRoot) ∧
      -- K7: a keystore root, of a keystore whose leaves carry the registered key hashes
      -- (`PV:355`)
      imtRoot H.h2 (kl.map (ksLeaf H nkOf)) = some pub.keystoreRoot ∧
      -- K6: token 0 when nothing is paid, canonical token otherwise (`PV:184-189`; `PL:164-168`)
      (pub.amountOut = 0 → pub.tokenIdOut = 0) ∧
      (pub.amountOut ≠ 0 → pub.tokenIdOut.val < ADDRESS_BOUND)
  | .ragequit pub _ _ kl =>
      -- K8: the commitment was created, the identifier is unspent, the value is non-zero
      -- (`PV:209-213`); canonical token (`PL:219-223`); K7 (`PV:214`)
      pub.commitment ∈ createdIn pre ∧ pub.nullifierHash ∉ spentIn pre ∧ pub.value ≠ 0 ∧
      pub.tokenId.val < ADDRESS_BOUND ∧
      imtRoot H.h2 (kl.map (ksLeaf H nkOf)) = some pub.keystoreRoot

/-- Every call of the trace passed the contract's checks against the calls before it. -/
def Executes (nkOf : F → F) (tr : List Call) : Prop :=
  ∀ pre c post, tr = pre ++ c :: post → CallChecks H nkOf pre c

/-- S5a for the trace: every call's witness satisfies its circuit for its public values. -/
def TraceAccepted (DAccepts : DepositPublic → DepositWitness → Prop)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)
    (RAccepts : RagequitPublic → RagequitWitness → Prop) (tr : List Call) : Prop :=
  ∀ c ∈ tr, match c with
    | .deposit pub w _ => DAccepts pub w
    | .transact n m pub w _ _ => TAccepts n m pub w
    | .ragequit pub w _ _ => RAccepts pub w

/-- Paid in, token `τ`: a deposit's value (`PV:114-119`; K9: the token moves exactly this
amount). -/
def Call.paidIn (τ : F) : Call → ℕ
  | .deposit pub _ _ => if pub.tokenId = τ then pub.value.val else 0
  | _ => 0

/-- Paid out, token `τ`: a transact's `amountOut` in `tokenIdOut` (`PV:183-186`), a ragequit's
`value` in `tokenId` (`PV:232-234`). -/
def Call.paidOut (τ : F) : Call → ℕ
  | .deposit .. => 0
  | .transact _ _ pub _ _ _ => if pub.tokenIdOut = τ then pub.amountOut.val else 0
  | .ragequit pub _ _ _ => if pub.tokenId = τ then pub.value.val else 0

def paidIn (tr : List Call) (τ : F) : ℕ := (tr.map (Call.paidIn τ)).sum
def paidOut (tr : List Call) (τ : F) : ℕ := (tr.map (Call.paidOut τ)).sum

/-! ## The named hash events -/

/-- One hash computation: its arity and inputs. -/
inductive HCall where
  | c1 (a : F)
  | c2 (a b : F)
  | c3 (a b c : F)
  | c4 (a b c d : F)

def HCall.out : HCall → F
  | .c1 a => H.h1 a
  | .c2 a b => H.h2 a b
  | .c3 a b c => H.h3 a b c
  | .c4 a b c d => H.h4 a b c d

def pairCalls (ps : List (F × F)) : List HCall := ps.map fun q => .c2 q.1 q.2

/-- The hash computations of a keystore membership: the owner's leaf and the path, and the
keystore's own leaves and inner nodes. -/
def keystoreCalls (nkOf : F → F) (owner nk rk : F) (path : List (Step F)) (kl : List (F × F)) :
    List HCall :=
  let leaf := keystoreLeaf H owner (nullifyingKeyHash H nk) (authDigest H rk)
  [.c1 nk, .c2 AUTH_TYPE_DIRECT_KEY rk, .c3 owner (H.h1 nk) (authDigest H rk)] ++
  pairCalls (pathPairs H.h2 leaf path) ++
  kl.map (fun ad => .c3 ad.1 (nkOf ad.1) ad.2) ++
  pairCalls (imtPairs H.h2 (kl.map (ksLeaf H nkOf)))

/-- The hash computations a call names: every opening its witness gives, every path step, every
leaf it creates. -/
def Call.hashCalls (nkOf : F → F) : Call → List HCall
  | .deposit pub w ts =>
      let p := w.pre H pub.tokenId pub.value
      [.c4 w.addrHash pub.tokenId pub.value METADATA_STANDARD, .c2 p w.depositSecret,
        .c2 p (w.label H pub.tokenId pub.value),
        .c3 COMMITMENT_LEAF_TAG pub.commitment ts]
  | .transact n m pub w ts kl =>
      keystoreCalls H nkOf w.owner w.nullifyingKey w.revocableKey w.keystorePath kl ++
      (List.finRange n).flatMap (fun i =>
        let x := w.inputs i
        let ah := noteAddressHash H w.owner x.secret
        let p := precommitment H ah x.token x.value METADATA_STANDARD
        let c := w.inCommitment H i
        [.c2 w.owner x.secret, .c4 ah x.token x.value METADATA_STANDARD, .c2 p x.label,
          .c3 COMMITMENT_LEAF_TAG c x.timestamp, .c2 w.nullifyingKey c] ++
        pairCalls (pathPairs H.h2 (commitmentLeaf H c x.timestamp) x.statePath)) ++
      (List.finRange m).flatMap (fun j =>
        let o := w.outputs j
        [.c4 o.addrHash o.token o.value METADATA_STANDARD,
          .c2 (precommitment H o.addrHash o.token o.value METADATA_STANDARD) o.label]) ++
      (List.ofFn pub.outputCommitments).map (fun c => .c3 COMMITMENT_LEAF_TAG c ts) ++
      (List.ofFn pub.nullifierHashes).map (fun nh => .c3 NULLIFIER_LEAF_TAG nh ts)
  | .ragequit pub w ts kl =>
      let ah := noteAddressHash H pub.owner w.secret
      let p := precommitment H ah pub.tokenId pub.value w.metadata
      keystoreCalls H nkOf pub.owner w.nullifyingKey w.revocableKey w.keystorePath kl ++
      [.c2 pub.owner w.secret, .c4 ah pub.tokenId pub.value w.metadata, .c2 p pub.label,
        .c2 w.nullifyingKey pub.commitment, .c3 NULLIFIER_LEAF_TAG pub.nullifierHash ts]

/-- All hash computations named by a trace, including the inner nodes of every prefix of the
state tree (every root the pool ever had is among them). -/
def traceCalls (nkOf : F → F) (tr : List Call) : List HCall :=
  tr.flatMap (Call.hashCalls H nkOf) ++
  (List.range ((leavesOf H tr).length + 1)).flatMap
    (fun k => pairCalls (imtPairs H.h2 ((leavesOf H tr).take k)))

/-- The exception: two different hash computations named by the trace have the same output.
This covers every collision of one arity and every equality across arities (a three-input leaf
equal to a two-input inner node, a one-input key hash equal to anything else). It is never a
statement about the hash function as a whole: both computations are named by the trace. -/
def Break (nkOf : F → F) (tr : List Call) : Prop :=
  ∃ p ∈ traceCalls H nkOf tr, ∃ q ∈ traceCalls H nkOf tr, p ≠ q ∧ p.out H = q.out H

/-- P1. **The pool never pays out more than was paid in, per token.** For every registry of
nullifying-key hashes `nkOf`, every trace the pool executed, with S5a for every call: for every
token, paid out ≤ paid in, or a named hash event of `Break` happened. -/
def P1_NoNetOutflow (DAccepts : DepositPublic → DepositWitness → Prop)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)
    (RAccepts : RagequitPublic → RagequitWitness → Prop) : Prop :=
  ∀ (nkOf : F → F) (tr : List Call), Executes H nkOf tr →
    TraceAccepted DAccepts TAccepts RAccepts tr →
    ∀ τ : F, paidOut tr τ ≤ paidIn tr τ ∨ Break H nkOf tr

/-- P1 from the single-proof properties: the claim to prove once, for every relation. Proved in `ConservationProof.lean`
(`p1_fromProperties`). -/
def P1_FromProperties : Prop :=
  ∀ (DAccepts : DepositPublic → DepositWitness → Prop)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)
    (RAccepts : RagequitPublic → RagequitWitness → Prop),
    D1_DepositNote H DAccepts → TransactSound H TAccepts → RagequitSound H RAccepts →
    P1_NoNetOutflow H DAccepts TAccepts RAccepts

end PPStatement
