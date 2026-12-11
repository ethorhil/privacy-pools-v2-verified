import PPStatement.Conservation
import PPStatement.Imt

/-!
# The pool's storage, as the contracts keep it

A state machine of the contracts' storage, in this package's names: the public values and
witnesses of `Properties.lean`, the hashes `H.h1`..`H.h4`.
It is more detailed than the trace model of `Conservation.lean`: it keeps the root history, the
keystore's current root and the liveness of its previous roots, registration and update of keys,
and the ASP registry. `StorageRefines.lean` proves that every run of it is, call for call, a trace
that `Conservation.lean` calls executed, with the same amounts paid in and out per token.

A state machine over the calls that move value or change what a proof can be checked against:
deposit, transact and ragequit on the pool (`contracts/PoolVault.sol`), registration and update of
keys in the keystore (`contracts/Keystore.sol`), and new ASP roots (`contracts/ASPRegistry.sol`).
One pool holds every token; the token of a call is a public value of its proof.

Left out on purpose: the Entrypoint's asset configuration, minimum and vetting fee
(`Entrypoint.sol:57-92`; they only restrict deposits, and the fee never reaches the pool); pausing
(only restricts deposit and transact, `PoolVault.sol:100,141`); every admin call (`setKeystore`,
`setAspRegistry`, verifier changes, upgrades, `setMaxStateTreeSize`, keystore liveness and size
changes): the model fixes one configuration (`Config`) and one keystore for the whole run (K7;
`ASSUMPTIONS.md`, admin trust); token transfers move exactly the stated amount (K9).

`now` is `block.timestamp` of the call. Nothing in the model orders the `now` of different calls.

Paths: bare paths are under `packages/contracts/src/`; `ref/` is this repo's copy of
`@zk-kit/lean-imt.sol` 2.0.1.
-/

namespace PPStatement

variable (H : Hashes)

/-! ## Configuration and state -/

/-- What the admin set at deployment and the model keeps fixed. -/
structure Config where
  /-- `rootHistorySize`, `RootBufferUpgradeable.sol:36-42`. -/
  rootHistorySize : ℕ
  /-- `maxStateTreeSize`, `PoolVault.sol:89,125,177,224`. -/
  maxStateTreeSize : ℕ
  /-- `maxKeystoreTreeSize`, `Keystore.sol:67,211`. -/
  maxKeystoreTreeSize : ℕ
  /-- `keystoreRootLiveness`, `Keystore.sol:66,232`. -/
  keystoreRootLiveness : ℕ
  /-- The `(n, m)` with a registered transact verifier, `TransactVerifierRouter.sol:51-54,88-93`. -/
  sizes : ℕ → ℕ → Prop

/-- Storage that the three proofs touch, plus ghost history (marked) that the contracts do not
store but that the refinement is stated over. -/
structure PoolState where
  /-- The state tree's leaves in index order (`IPoolVault.sol:54`). -/
  tree : List F
  /-- Every root written to the root buffer, newest first (`RootBufferUpgradeable.sol:87-96`). -/
  rootHist : List F
  /-- `commitments`: commitment ↦ block time recorded, 0 if none (`IPoolVault.sol:56`). -/
  commitments : F → ℕ
  /-- `spentNullifiers`: nullifier hash ↦ block time spent, 0 if unspent (`IPoolVault.sol:55`). -/
  spent : F → ℕ
  /-- The keystore tree's leaves in index order (`IKeystore.sol:26-33`). -/
  ks : List F
  /-- `nullifyingKeys`: account ↦ nullifying key hash, 0 if none (`IKeystore.sol:32`). -/
  nkh : F → F
  /-- `currentRoot` of the keystore (`IKeystore.sol:27`). -/
  ksCurrent : F
  /-- `previousRoots`: root ↦ valid-until time (`IKeystore.sol:30`). -/
  ksValidUntil : F → ℕ
  /-- Ghost: every keystore leaf list the keystore has had, newest first. -/
  ksHist : List (List F)
  /-- `associationSets` roots in posting order (`ASPRegistry.sol:57`). -/
  asp : List F

/-- Storage at deployment: all zero. -/
def PoolState.initial : PoolState :=
  ⟨[], [], fun _ => 0, fun _ => 0, [], fun _ => 0, 0, fun _ => 0, [], []⟩

variable (cfg : Config)

/-- `isKnownRoot` of the pool, `RootBufferUpgradeable.sol:64-78`: non-zero and among the last
`rootHistorySize` roots written (the loop visits every slot of the ring once). -/
def PoolState.knownStateRoot (s : PoolState) (r : F) : Prop :=
  r ≠ 0 ∧ r ∈ s.rootHist.take cfg.rootHistorySize

/-- `isKnownRoot` of the keystore, `Keystore.sol:181-187`. -/
def PoolState.knownKeystoreRoot (s : PoolState) (now : ℕ) (r : F) : Prop :=
  r ≠ 0 ∧ (r = s.ksCurrent ∨ now < s.ksValidUntil r)

/-- `latestASPRoot`, `ASPRegistry.sol:67-71`: reverts (`none`) if nothing was posted. -/
def PoolState.latestASP (s : PoolState) : Option F := s.asp.getLast?

open Classical in
/-- Insert leaves into the state tree with `insert`/`insertMany`'s checks and the size cap
(`PoolVault.sol:125-127,177-179,224-226`; `ref/InternalLeanIMT-2.0.1.sol:41-47,96-107`), and write
the new root to the buffer. The root is the contract's `leanRoot` (`Imt.lean`; equal to `imtRoot`
by `treeAgree`). -/
noncomputable def PoolState.insertLeaves (s : PoolState) (ls : List F) : Option PoolState :=
  if (∀ x ∈ ls, x ≠ 0 ∧ x ∉ s.tree) ∧ ls.Nodup ∧ s.tree.length + ls.length ≤ cfg.maxStateTreeSize
  then
    let t := s.tree ++ ls
    some { s with tree := t, rootHist := leanRoot H.h2 t :: s.rootHist }
  else none

/-- The keystore's `_updateRoot`, `Keystore.sol:226-240`, with the ghost history. -/
def PoolState.setKeystore (s : PoolState) (now : ℕ) (ks : List F) : PoolState :=
  let r := leanRoot H.h2 ks
  let vu := (if s.ksCurrent ≠ 0 then
      Function.update s.ksValidUntil s.ksCurrent (now + cfg.keystoreRootLiveness)
    else s.ksValidUntil)
  { s with
    ks := ks
    ksCurrent := r
    ksValidUntil := Function.update vu r 0
    ksHist := ks :: s.ksHist }

/-- The field element of a block time (`block.timestamp` hashed as a `uint256`). -/
def tsF (now : ℕ) : F := (now : F)

/-! ## The calls -/

open Classical in
/-- `deposit`, `PoolVault.sol:97-134`. `contextOk` is the check `:105-108`; `verified` the
verifier's answer `:102`; the token check is `ProofLibV2.sol:87-91`. -/
noncomputable def PoolState.deposit (s : PoolState) (p : DepositPublic) (now : ℕ)
    (contextOk verified : Prop) : Option PoolState :=
  if verified ∧ contextOk ∧ p.tokenId.val < ADDRESS_BOUND ∧ s.commitments p.commitment = 0 ∧
      now ≠ 0 then
    ({ s with commitments := Function.update s.commitments p.commitment now }.insertLeaves H cfg
      [commitmentLeaf H p.commitment (tsF now)])
  else none

open Classical in
/-- `transact`, `PoolVault.sol:137-203,352-372`, of size `n` in, `m` out. `callerOk` is `:143`,
`contextOk` `:146-149`, `verified` the router's answer `:358-371`; the token checks are
`ProofLibV2.sol:164-168` and `PoolVault.sol:184-189`; the sizes `TransactVerifierRouter.sol:88-93`. -/
noncomputable def PoolState.transact (s : PoolState) {n m : ℕ} (p : TransactPublic n m) (now : ℕ)
    (callerOk contextOk verified : Prop) : Option PoolState :=
  let cs := List.ofFn p.outputCommitments
  let ns := List.ofFn p.nullifierHashes
  if callerOk ∧ contextOk ∧ s.knownStateRoot cfg p.stateRoot ∧
      s.knownKeystoreRoot now p.keystoreRoot ∧ s.latestASP = some p.aspRoot ∧
      p.tokenIdOut.val < ADDRESS_BOUND ∧ 1 ≤ n ∧ 1 ≤ m ∧ cfg.sizes n m ∧ verified ∧
      (∀ c ∈ cs, s.commitments c = 0) ∧ cs.Nodup ∧
      (∀ x ∈ ns, s.spent x = 0) ∧ ns.Nodup ∧ now ≠ 0 ∧
      (p.amountOut = 0 → p.tokenIdOut = 0) then
    ({ s with commitments := fun c => if c ∈ cs then now else s.commitments c,
              spent := fun x => if x ∈ ns then now else s.spent x }.insertLeaves H cfg
      (cs.map (fun c => commitmentLeaf H c (tsF now)) ++
        ns.map (fun x => nullifierLeaf H x (tsF now))))
  else none

open Classical in
/-- `ragequit`, `PoolVault.sol:206-244`. `sender` is `msg.sender` as a number; the contract
compares it with the low 160 bits of the owner signal (`ProofLibV2.sol:205-207`). -/
noncomputable def PoolState.ragequit (s : PoolState) (p : RagequitPublic) (sender now : ℕ)
    (verified : Prop) : Option PoolState :=
  if sender = p.owner.val % 2 ^ 160 ∧ p.value ≠ 0 ∧ s.commitments p.commitment ≠ 0 ∧
      s.spent p.nullifierHash = 0 ∧ s.knownKeystoreRoot now p.keystoreRoot ∧ verified ∧
      p.tokenId.val < ADDRESS_BOUND ∧ now ≠ 0 then
    ({ s with spent := Function.update s.spent p.nullifierHash now }.insertLeaves H cfg
      [nullifierLeaf H p.nullifierHash (tsF now)])
  else none

open Classical in
/-- `setAuthPolicy` / `setAuthPolicyWithSig`, `Keystore.sol:80-98,202-220`, for `account` (the
caller, or the signer whose signature checked). -/
noncomputable def PoolState.register (s : PoolState) (account digest nkh : F) (now : ℕ) :
    Option PoolState :=
  let leaf := keystoreLeaf H account nkh digest
  if s.nkh account = 0 ∧ nkh ≠ 0 ∧ s.ks.length + 1 ≤ cfg.maxKeystoreTreeSize ∧
      leaf ≠ 0 ∧ leaf ∉ s.ks then
    some ({ s with nkh := Function.update s.nkh account nkh }.setKeystore H cfg now (s.ks ++ [leaf]))
  else none

/-- `updateAuthPolicy`, `Keystore.sol:101-119`, by `account`; a wrong sibling list only reverts. -/
noncomputable def PoolState.updateAuth (s : PoolState) (account oldDigest newDigest : F)
    (now : ℕ) : Option PoolState :=
  if s.nkh account = 0 then none
  else
    match updateLeaves s.ks (keystoreLeaf H account (s.nkh account) oldDigest)
        (keystoreLeaf H account (s.nkh account) newDigest) with
    | none => none
    | some ks => some (s.setKeystore H cfg now ks)

/-- `updateASPRoot`, `ASPRegistry.sol:52-59` (postman only). -/
def PoolState.postASP (s : PoolState) (r : F) : Option PoolState :=
  if r ≠ 0 then some { s with asp := s.asp ++ [r] } else none

/-! ## Runs -/

/-- One call, with the witness the prover used for a proof call (S5a: an accepted proof comes from
one). -/
inductive PoolStep where
  | deposit (p : DepositPublic) (now : ℕ) (contextOk verified : Prop) (w : DepositWitness)
  | transact (n m : ℕ) (p : TransactPublic n m) (now : ℕ) (callerOk contextOk verified : Prop)
      (w : TransactWitness n m)
  | ragequit (p : RagequitPublic) (sender now : ℕ) (verified : Prop) (w : RagequitWitness)
  | register (account digest nkh : F) (now : ℕ)
  | updateAuth (account oldDigest newDigest : F) (now : ℕ)
  | postASP (r : F)

/-- Run one call; `none` is a revert. -/
noncomputable def PoolStep.exec (s : PoolState) : PoolStep → Option PoolState
  | .deposit p now co ver _ => s.deposit H cfg p now co ver
  | .transact _ _ p now ca co ver _ => s.transact H cfg p now ca co ver
  | .ragequit p snd now ver _ => s.ragequit H cfg p snd now ver
  | .register a d k now => s.register H cfg a d k now
  | .updateAuth a o n now => s.updateAuth H cfg a o n now
  | .postASP r => s.postASP r

/-- `Run tr s`: from `PoolState.initial`, every call of `tr` succeeds and the pool ends in `s`. -/
inductive Run : List PoolStep → PoolState → Prop
  | nil : Run [] PoolState.initial
  | snoc {tr s s' st} : Run tr s → st.exec H cfg s = some s' → Run (tr ++ [st]) s'

/-- Paid into the pool in token `τ`: a deposit's value (`PoolVault.sol:114-119`). -/
def PoolStep.paidIn (τ : F) : PoolStep → ℕ
  | .deposit p .. => if p.tokenId = τ then p.value.val else 0
  | _ => 0

/-- Paid out of the pool in token `τ`: a transact's `amountOut` in `tokenIdOut`
(`PoolVault.sol:183-186`), a ragequit's `value` in `tokenId` (`PoolVault.sol:232-234`). -/
def PoolStep.paidOut (τ : F) : PoolStep → ℕ
  | .transact _ _ p .. => if p.tokenIdOut = τ then p.amountOut.val else 0
  | .ragequit p .. => if p.tokenId = τ then p.value.val else 0
  | _ => 0

def runPaidIn (tr : List PoolStep) (τ : F) : ℕ := (tr.map (PoolStep.paidIn τ)).sum
def runPaidOut (tr : List PoolStep) (τ : F) : ℕ := (tr.map (PoolStep.paidOut τ)).sum

/-- S5a for one call: if the verifier accepted, the witness is accepted by the circuit. -/
def PoolStep.Accepted (DAccepts : DepositPublic → DepositWitness → Prop)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)
    (RAccepts : RagequitPublic → RagequitWitness → Prop) : PoolStep → Prop
  | .deposit p _ _ ver w => ver → DAccepts p w
  | .transact n m p _ _ _ ver w => ver → TAccepts n m p w
  | .ragequit p _ _ ver w => ver → RAccepts p w
  | _ => True

end PPStatement
