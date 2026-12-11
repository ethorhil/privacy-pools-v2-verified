import PP.Circuit.Deposit
import PP.Circuit.Ragequit
import PP.Circuit.Transact
import PPStatement

/-!
# The top theorem: statement and instantiation

Against the statement in `./statement` (the package `PPStatement`, required in `lakefile.lean`).
The proposition to prove is
`PPStatement.HoldsForSignals H DSig TSig RSig` (`PPStatement/Statement.lean:54`); this file
defines `H`, `DSig`, `TSig`, `RSig` and names the conclusion `TopStatement`.

1. `H.h1` .. `H.h4` are `Specs.PoseidonOptimized.poseidon` at `params_t2` .. `params_t5`: what the
   copy's one- to four-input Poseidon components compute (`Circomlib.Poseidon.soundness`). That
   these equal circomlib's Poseidon is tested, not proved (`PP/Vectors.lean`, `match/REPORT.md`).
2. `DSig s w`: some assignment `env` of every variable of the copied deposit circuit
   (`PP.Deposit.main`, inputs at variables 0 to 4 as exported) satisfies every flat constraint
   (`Operations.ConstraintsHold`, subcircuits included), its four public signals in verifier order
   are `s` (output first, then the public inputs in the order of `main/deposit.circom`), and its
   two private inputs are `w`.
3. `RSig s w`: the same for `PP.Ragequit.main 18` (`main/ragequit.circom`): seven public signals
   (the two outputs, then `keystoreRoot, ownerAddress, value, tokenId, label`), private inputs
   read into `w`; the keystore path is read by `pathOf`.
4. `TSig n m s w`: the same for `PP.Transact.main` at `(n, m, 22, 18, 18)`: `n + m + 6` public
   signals (the `n` nullifier hashes, the `m` output commitments, then `stateRoot, keystoreRoot,
   associationSetRoot, amountOut, tokenIdOut, context`). Every spent and created note gets the
   circuit's single `tokenId`. For sizes the template cannot be built at (`n = 0` or `m = 0`)
   `TSig` is `False`; the statement claims transact properties for deployed sizes only.
5. `pathOf siblings index depth`: the Merkle path the template hashes along, as the statement's
   steps: levels `0 .. depth-1` (the zk-kit template's output is the node after `depth` levels),
   sibling `siblings[i]`, node on the left when bit `i` of `index` is 0 (`PP.BinaryMerkleRoot.levelSpec`).
   Siblings above `depth` do not enter.

Lookups: `Operations.ConstraintsHold` also has a lookup clause; the copies have no lookups (CLean's
R1CS export refuses any, and all exports ran). Shown by running the export, not proved here.

`PPStatement.F = ZMod SNARK_SCALAR_FIELD` and `Specs.Poseidon.F = ZMod BN254_PRIME` are the same
type (`field_eq`, by `rfl`).
-/

namespace PP.Main

open Specs.Poseidon (BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 params_t5 poseidon)

abbrev F := Specs.Poseidon.F

theorem field_eq : PPStatement.F = Specs.Poseidon.F := rfl

/-! ## The hashes -/

def H : PPStatement.Hashes where
  h1 a := poseidon params_t2 #v[a]
  h2 a b := poseidon params_t3 #v[a, b]
  h3 a b c := poseidon params_t4 #v[a, b, c]
  h4 a b c d := poseidon params_t5 #v[a, b, c, d]

/-! ## Merkle paths -/

/-- The path `PP.BinaryMerkleRoot` hashes along: one step for each level below `depth`. -/
def pathOf {d : ℕ} (siblings : Vector F d) (index depth : F) :
    List (PPStatement.Step PPStatement.F) :=
  (List.finRange d).filterMap fun i =>
    if i.val < depth.val then
      some ⟨siblings[i], decide ((Utils.Bits.fieldToBits d index)[i] = 0)⟩
    else none

/-! ## Deposit -/

namespace Deposit

def numInputs : ℕ := 5
def inputVars : Var PP.Deposit.Inputs F := varFromOffset PP.Deposit.Inputs 0
def ops : Operations F := (PP.Deposit.main inputVars).operations numInputs
def outputVar : Var field F := (PP.Deposit.main inputVars).output numInputs

end Deposit

def DSig (s : Fin 4 → PPStatement.F) (w : PPStatement.DepositWitness) : Prop :=
  ∃ env : Environment F,
    Deposit.ops.ConstraintsHold env ∧
    eval env Deposit.inputVars =
      { tokenId := s 1, value := s 2, context := s 3,
        noteAddressHash := w.addrHash, depositSecret := w.depositSecret } ∧
    Expression.eval env Deposit.outputVar = s 0

/-! ## Ragequit, deployed at depth 18 -/

namespace Ragequit

def depth : ℕ := 18

theorem two_pow_depth_lt : 2^depth < BN254_PRIME := by
  unfold depth BN254_PRIME BN254.scalarFieldSize; norm_num

def numInputs : ℕ := 11 + depth
def inputVars : Var (PP.Ragequit.Inputs depth) F := varFromOffset (PP.Ragequit.Inputs depth) 0
def ops : Operations F := (PP.Ragequit.main depth two_pow_depth_lt inputVars).operations numInputs
def outputVars : Var PP.Ragequit.Outputs F :=
  (PP.Ragequit.main depth two_pow_depth_lt inputVars).output numInputs

end Ragequit

def RSig (s : Fin 7 → PPStatement.F) (w : PPStatement.RagequitWitness) : Prop :=
  ∃ env : Environment F,
    Ragequit.ops.ConstraintsHold env ∧
    (let e := eval env Ragequit.inputVars
     -- the five public inputs
     e.keystoreRoot = s 2 ∧ e.ownerAddress = s 3 ∧ e.value = s 4 ∧ e.tokenId = s 5 ∧
     e.label = s 6 ∧
     -- the private inputs
     e.noteSecret = w.secret ∧ e.metadata = w.metadata ∧
     e.privateNullifyingKey = w.nullifyingKey ∧ e.privateRevocableKey = w.revocableKey ∧
     pathOf e.keystoreSiblings e.keystoreLeafIndex e.keystoreTreeDepth = w.keystorePath) ∧
    eval env Ragequit.outputVars = { nullifierHash := s 0, commitment := s 1 }

/-! ## Transact, deployed as `Transact(n, m, 22, 18, 18)` -/

namespace Transact

def stateDepth : ℕ := 22
def keystoreDepth : ℕ := 18
def aspDepth : ℕ := 18

theorem two_pow_22_lt : 2^stateDepth < BN254_PRIME := by
  unfold stateDepth BN254_PRIME BN254.scalarFieldSize; norm_num

theorem two_pow_18_lt : 2^keystoreDepth < BN254_PRIME := by
  unfold keystoreDepth BN254_PRIME BN254.scalarFieldSize; norm_num

abbrev Inputs (n m : ℕ) := PP.Transact.Inputs n m stateDepth keystoreDepth aspDepth

def numInputs (n m : ℕ) : ℕ := 30 + 48 * n + 3 * m

def inputVars (n m : ℕ) : Var (Inputs n m) F := varFromOffset (Inputs n m) 0

section
variable (n m : ℕ) [NeZero n] [NeZero m] (hsize : n + m < 2^64)

def ops : Operations F :=
  (PP.Transact.main hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt (inputVars n m)).operations
    (numInputs n m)

def outputVars : Var (PP.Transact.Outputs n m) F :=
  (PP.Transact.main hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt (inputVars n m)).output
    (numInputs n m)

/-- `TSig` at a size the template can be built at. -/
def SigOf (s : Fin (n + m + 6) → PPStatement.F) (w : PPStatement.TransactWitness n m) : Prop :=
  ∃ env : Environment F,
    (ops n m hsize).ConstraintsHold env ∧
    (let e := eval env (inputVars n m)
     -- the six public inputs
     e.stateRoot = s ⟨n + m, by omega⟩ ∧ e.keystoreRoot = s ⟨n + m + 1, by omega⟩ ∧
     e.associationSetRoot = s ⟨n + m + 2, by omega⟩ ∧ e.amountOut = s ⟨n + m + 3, by omega⟩ ∧
     e.tokenIdOut = s ⟨n + m + 4, by omega⟩ ∧ e.context = s ⟨n + m + 5, by omega⟩ ∧
     -- the private inputs
     e.ownerAddress = w.owner ∧ e.privateNullifyingKey = w.nullifyingKey ∧
     e.privateRevocableKey = w.revocableKey ∧
     pathOf e.keystoreSiblings e.keystoreLeafIndex e.keystoreTreeDepth = w.keystorePath ∧
     (∀ i : Fin n, w.inputs i =
       { secret := e.noteSecret[i], value := e.value[i], token := e.tokenId,
         label := e.label[i], timestamp := e.timestamp[i],
         statePath := pathOf e.stateSiblings[i] e.stateLeafIndex[i] e.stateTreeDepth[i],
         aspPath := pathOf e.associationSetSiblings[i] e.associationSetLeafIndex[i]
           e.associationSetTreeDepth[i] }) ∧
     (∀ j : Fin m, w.outputs j =
       { addrHash := e.outputNoteAddressHash[j], token := e.tokenId, value := e.outputValue[j],
         label := e.outputLabel[j] })) ∧
    (let o := eval env (outputVars n m hsize)
     (∀ i : Fin n, o.nullifierHashes[i] = s ⟨i, by omega⟩) ∧
     (∀ j : Fin m, o.outputCommitments[j] = s ⟨n + j, by omega⟩))

end

end Transact

def TSig (n m : ℕ) (s : Fin (n + m + 6) → PPStatement.F) (w : PPStatement.TransactWitness n m) :
    Prop :=
  if h : 0 < n ∧ 0 < m ∧ n + m < 2^64 then
    haveI : NeZero n := ⟨by omega⟩
    haveI : NeZero m := ⟨by omega⟩
    Transact.SigOf n m h.2.2 s w
  else False

/-! ## The conclusion -/

/-- The top theorem's conclusion. -/
def TopStatement : Prop := PPStatement.HoldsForSignals H DSig TSig RSig

end PP.Main
