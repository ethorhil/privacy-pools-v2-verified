import PP.Mutants.TransactComplete

/-!
# Transact mutants: the statement catches them

For each seeded bug, a concrete honest prover of the mutant (inputs meeting `InputFacts fl`, so
accepted by `flat_complete`) whose accepted witness breaks the named property.

`accepts_of_facts`: inputs `x` meeting `InputFacts fl x` give an accepted public signal vector for
the witness `witOf x` read from `x` as `SigOf` reads it, with `amountOut`, `tokenIdOut` from `x`.
`withRoots fl x`: `x` with its three roots set to the circuit's own values (from input `0`).
-/

namespace PP.Mutants.Transact

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 params_t5 poseidon)
open PPStatement (TransactPublic TransactWitness)
open PP.Main (pathOf)

/-- The witness `SigOf` reads from inputs `x`. -/
def witOf {n m : ℕ} (x : PP.Main.Transact.Inputs n m F) : TransactWitness n m where
  owner := x.ownerAddress
  nullifyingKey := x.privateNullifyingKey
  revocableKey := x.privateRevocableKey
  keystorePath := pathOf x.keystoreSiblings x.keystoreLeafIndex x.keystoreTreeDepth
  inputs i :=
    { secret := x.noteSecret[i], value := x.value[i], token := x.tokenId,
      label := x.label[i], timestamp := x.timestamp[i],
      statePath := pathOf x.stateSiblings[i] x.stateLeafIndex[i] x.stateTreeDepth[i],
      aspPath := pathOf x.associationSetSiblings[i] x.associationSetLeafIndex[i]
        x.associationSetTreeDepth[i] }
  outputs j :=
    { addrHash := x.outputNoteAddressHash[j], token := x.tokenId, value := x.outputValue[j],
      label := x.outputLabel[j] }

/-- The public signal vector: nullifier hashes, output commitments, the six public inputs. -/
def sigs {n m : ℕ} (nh : Vector F n) (oc : Vector F m) (x : PP.Main.Transact.Inputs n m F) :
    Fin (n + m + 6) → F := fun k =>
  if h1 : k.val < n then nh[k.val]
  else if h2 : k.val < n + m then oc[k.val - n]
  else if k.val = n + m then x.stateRoot
  else if k.val = n + m + 1 then x.keystoreRoot
  else if k.val = n + m + 2 then x.associationSetRoot
  else if k.val = n + m + 3 then x.amountOut
  else if k.val = n + m + 4 then x.tokenIdOut
  else x.context

theorem accepts_of_facts (fl : Flags) (n m : ℕ) [NeZero n] [NeZero m] (hn : n ≤ 5) (hm : m ≤ 5)
    (x : PP.Main.Transact.Inputs n m F) (hx : InputFacts fl x) :
    ∃ pub, TAccepts fl n m pub (witOf x) ∧ pub.amountOut = x.amountOut ∧
      pub.tokenIdOut = x.tokenIdOut ∧ pub.stateRoot = x.stateRoot := by
  have hn0 : 0 < n := NeZero.pos n
  have hm0 : 0 < m := NeZero.pos m
  have hsize : n + m < 2^64 := by
    have : (2:ℕ)^64 = 18446744073709551616 := by norm_num
    omega
  obtain ⟨env, hc, hxe⟩ := flat_complete fl hsize x hx
  subst hxe
  set o := eval env (outputVars fl n m hsize) with ho
  set s := sigs o.nullifierHashes o.outputCommitments (eval env (PP.Main.Transact.inputVars n m))
    with hs
  have h0 : ¬ (n + m < n) := by omega
  have h1 : ¬ (n + m + 1 < n) := by omega
  have h2 : ¬ (n + m + 2 < n) := by omega
  have h3 : ¬ (n + m + 3 < n) := by omega
  have h4 : ¬ (n + m + 4 < n) := by omega
  have h5 : ¬ (n + m + 5 < n) := by omega
  refine ⟨TransactPublic.ofSignals n m s, ⟨s, rfl, ?_⟩, ?_, ?_, ?_⟩
  · unfold TSig
    rw [dite_eq_left_of_eq_true (eq_true ⟨hn0, hm0, hsize⟩)]
    refine ⟨env, hc, ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, fun i => rfl, fun j => rfl⟩,
      fun i => ?_, fun j => ?_⟩
    all_goals simp [hs, sigs, ho, h0, h1, h2, h3, h4, h5]
  all_goals (simp [TransactPublic.ofSignals, hs, sigs, h0, h1, h2, h3, h4, h5]; try rfl)

open PP.BinaryMerkleRoot (nodeAt levelSpec)

/-- All inputs zero. -/
def zeroIn (n m : ℕ) : PP.Main.Transact.Inputs n m F where
  stateRoot := 0
  keystoreRoot := 0
  associationSetRoot := 0
  amountOut := 0
  tokenIdOut := 0
  context := 0
  ownerAddress := 0
  privateNullifyingKey := 0
  privateRevocableKey := 0
  keystoreLeafIndex := 0
  keystoreSiblings := Vector.replicate _ 0
  keystoreTreeDepth := 0
  noteSecret := Vector.replicate _ 0
  value := Vector.replicate _ 0
  label := Vector.replicate _ 0
  tokenId := 0
  stateLeafIndex := Vector.replicate _ 0
  stateSiblings := Vector.replicate _ (Vector.replicate _ 0)
  stateTreeDepth := Vector.replicate _ 0
  associationSetLeafIndex := Vector.replicate _ 0
  associationSetSiblings := Vector.replicate _ (Vector.replicate _ 0)
  associationSetTreeDepth := Vector.replicate _ 0
  timestamp := Vector.replicate _ 0
  outputNoteAddressHash := Vector.replicate _ 0
  outputValue := Vector.replicate _ 0
  outputLabel := Vector.replicate _ 0

/-- `x` with its three roots set to what the circuit computes (for the state and association-set
roots, from input `0`). -/
def withRoots (fl : Flags) {n m : ℕ} [NeZero n] (x : PP.Main.Transact.Inputs n m F) :
    PP.Main.Transact.Inputs n m F :=
  { x with
    keystoreRoot := nodeAt (PP.Transact.keystoreLeafOf x) x.keystoreSiblings
      (Utils.Bits.fieldToBits 18 x.keystoreLeafIndex) x.keystoreTreeDepth.val
    stateRoot := nodeAt (stateLeafOf fl x 0) x.stateSiblings[(0 : Fin n)]
      (Utils.Bits.fieldToBits 22 x.stateLeafIndex[(0 : Fin n)]) x.stateTreeDepth[(0 : Fin n)].val
    associationSetRoot := nodeAt (poseidon params_t2 #v[x.label[(0 : Fin n)]])
      x.associationSetSiblings[(0 : Fin n)]
      (Utils.Bits.fieldToBits 18 x.associationSetLeafIndex[(0 : Fin n)])
      x.associationSetTreeDepth[(0 : Fin n)].val }

theorem facts_withRoots (fl : Flags) {n m : ℕ} [NeZero n] (x : PP.Main.Transact.Inputs n m F)
    (htok : x.tokenId.val < 2^160) (htokOut : x.tokenIdOut.val < 2^160)
    (hkd : x.keystoreTreeDepth.val ≤ 18) (hki : x.keystoreLeafIndex.val < 2^18)
    (hin : ∀ i : Fin n,
      x.stateTreeDepth[i].val ≤ 22 ∧ x.associationSetTreeDepth[i].val ≤ 18 ∧
      (fl.range128 = true → x.value[i].val < 2^128) ∧
      x.stateLeafIndex[i].val < 2^22 ∧ x.associationSetLeafIndex[i].val < 2^18)
    (hroots : ∀ i : Fin n,
      nodeAt (stateLeafOf fl x 0) x.stateSiblings[(0 : Fin n)]
          (Utils.Bits.fieldToBits 22 x.stateLeafIndex[(0 : Fin n)])
          x.stateTreeDepth[(0 : Fin n)].val =
        nodeAt (stateLeafOf fl x i) x.stateSiblings[i]
          (Utils.Bits.fieldToBits 22 x.stateLeafIndex[i]) x.stateTreeDepth[i].val ∧
      nodeAt (poseidon params_t2 #v[x.label[(0 : Fin n)]]) x.associationSetSiblings[(0 : Fin n)]
          (Utils.Bits.fieldToBits 18 x.associationSetLeafIndex[(0 : Fin n)])
          x.associationSetTreeDepth[(0 : Fin n)].val =
        nodeAt (poseidon params_t2 #v[x.label[i]]) x.associationSetSiblings[i]
          (Utils.Bits.fieldToBits 18 x.associationSetLeafIndex[i])
          x.associationSetTreeDepth[i].val)
    (hout : ∀ j : Fin m, fl.range128 = true → x.outputValue[j].val < 2^128)
    (hvc : if fl.vcCopy then PP.ValueConservation.Spec (PP.Transact.conservationInputs x)
      else VC.ProverAssumptions fl (PP.Transact.conservationInputs x))
    (htc : fl.tokenCons = true → x.amountOut ≠ 0 → x.tokenId = x.tokenIdOut) :
    InputFacts fl (withRoots fl x) := by
  refine ⟨htok, htokOut, hkd, hki, rfl, fun i => ?_, hout, hvc, htc⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hin i
  exact ⟨h1, h2, h3, h4, (hroots i).1, h5, (hroots i).2⟩

theorem roots_one (fl : Flags) {m : ℕ} (x : PP.Main.Transact.Inputs 1 m F) (i : Fin 1) :
      nodeAt (stateLeafOf fl x 0) x.stateSiblings[(0 : Fin 1)]
          (Utils.Bits.fieldToBits 22 x.stateLeafIndex[(0 : Fin 1)])
          x.stateTreeDepth[(0 : Fin 1)].val =
        nodeAt (stateLeafOf fl x i) x.stateSiblings[i]
          (Utils.Bits.fieldToBits 22 x.stateLeafIndex[i]) x.stateTreeDepth[i].val ∧
      nodeAt (poseidon params_t2 #v[x.label[(0 : Fin 1)]]) x.associationSetSiblings[(0 : Fin 1)]
          (Utils.Bits.fieldToBits 18 x.associationSetLeafIndex[(0 : Fin 1)])
          x.associationSetTreeDepth[(0 : Fin 1)].val =
        nodeAt (poseidon params_t2 #v[x.label[i]]) x.associationSetSiblings[i]
          (Utils.Bits.fieldToBits 18 x.associationSetLeafIndex[i])
          x.associationSetTreeDepth[i].val := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact ⟨rfl, rfl⟩

theorem val_two_pow_128_sub_one : ((2 : F) ^ 128 - 1).val < 2^128 := by
  have h : ((2 : F) ^ 128 - 1) = ((2^128 - 1 : ℕ) : F) := by
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; norm_num
  rw [h, ZMod.val_natCast_of_lt (by unfold BN254_PRIME BN254.scalarFieldSize; norm_num)]
  norm_num

theorem val_lit (k : ℕ) (hk : k < 2^128) : ((k : ℕ) : F).val = k :=
  ZMod.val_natCast_of_lt (lt_trans hk (by unfold BN254_PRIME BN254.scalarFieldSize; norm_num))

theorem val_one' : (1 : F).val = 1 := by simpa using val_lit 1 (by norm_num)
theorem val_two' : (2 : F).val = 2 := by simpa using val_lit 2 (by norm_num)
theorem val_five' : (5 : F).val = 5 := by simpa using val_lit 5 (by norm_num)
theorem val_ten' : (10 : F).val = 10 := by simpa using val_lit 10 (by norm_num)

theorem val_lt_of_eq (a : F) (h : a = 2^128 - 1) : a.val < 2^128 := h ▸ val_two_pow_128_sub_one

theorem foldl_id {α : Type} (k : ℕ) (a : α) : Fin.foldl k (fun x _ => x) a = a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Fin.foldl_succ]; exact ih a

/-- `nodeAt` after one level is one `levelSpec`. -/
theorem nodeAt_one {k : ℕ} (leaf : F) (sibs bits : Vector F (k + 1)) :
    nodeAt leaf sibs bits 1 = levelSpec leaf sibs[0] bits[0] := by
  simp [nodeAt, Fin.foldl_succ, foldl_id]

/-- Two leaves side by side, each the other's sibling, at indices 0 and 1: one root. -/
theorem pair_root {d : ℕ} (a b : F) :
    nodeAt a ((Vector.replicate (d + 1) 0).set 0 b) (Utils.Bits.fieldToBits (d + 1) 0) 1 =
      nodeAt b ((Vector.replicate (d + 1) 0).set 0 a) (Utils.Bits.fieldToBits (d + 1) 1) 1 := by
  rw [nodeAt_one, nodeAt_one, Utils.Bits.getElem_fieldToBits, Utils.Bits.getElem_fieldToBits]
  simp [levelSpec, val_one']

/-- T5 at token `0` for `witOf x`, read in the circuit's field. -/
theorem T5_at {n m : ℕ} (x : PP.Main.Transact.Inputs n m F) (pub : TransactPublic n m)
    (hA : pub.amountOut = x.amountOut) (hT : pub.tokenIdOut = x.tokenIdOut)
    (h : (witOf x).inSum 0 =
      (witOf x).outSum 0 + (if pub.tokenIdOut = 0 then pub.amountOut.val else 0)) :
    (∑ i : Fin n, if x.tokenId = 0 then x.value[i].val else 0) =
      (∑ j : Fin m, if x.tokenId = 0 then x.outputValue[j].val else 0) +
        (if x.tokenIdOut = 0 then x.amountOut.val else 0) := by
  rw [hA, hT] at h
  exact h

/-- T6 at token `τ`, label `ℓ` for `witOf x`, read in the circuit's field. -/
theorem T6_at {n m : ℕ} (x : PP.Main.Transact.Inputs n m F) (τ ℓ : F)
    (h : (witOf x).outSumL τ ℓ ≤ (witOf x).inSumL τ ℓ) :
    (∑ j : Fin m, if x.tokenId = τ ∧ x.outputLabel[j] = ℓ then x.outputValue[j].val else 0) ≤
      (∑ i : Fin n, if x.tokenId = τ ∧ x.label[i] = ℓ then x.value[i].val else 0) := h

/-! ## `inherit` off: T7 fails -/

/-- One input (label 0, value 0), one output (label 1, value 0). -/
def xInherit : PP.Main.Transact.Inputs 1 1 F :=
  withRoots {Flags.copy with inherit := false} { zeroIn 1 1 with outputLabel := #v[1] }

theorem facts_inherit : InputFacts {Flags.copy with inherit := false} xInherit := by
  apply facts_withRoots
  all_goals try exact roots_one _ _
  all_goals simp [zeroIn, Flags.vcCopy, Flags.copy, VC.ProverAssumptions,
    PP.Transact.conservationInputs, VC.fieldLabelSum]
  exact val_two_pow_128_sub_one.trans_eq (by norm_num)

theorem inherit_caught :
    ¬ PPStatement.T7_LabelsInherited (TAccepts {Flags.copy with inherit := false}) := by
  intro h
  obtain ⟨pub, hacc, -, -, -⟩ := accepts_of_facts _ 1 1 (by norm_num) (by norm_num) _ facts_inherit
  obtain ⟨i, hi⟩ := h 1 1 pub _ (by decide) hacc 0
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h10 : (1 : F) = 0 := hi
  exact one_ne_zero h10

/-! ## `range128` off: T5 fails (an output of value `-1`) -/

/-- One input of value 1, outputs of value 2 and `-1`; all labels and tokens 0. -/
def xRange128 : PP.Main.Transact.Inputs 1 2 F :=
  withRoots {Flags.copy with range128 := false}
    { zeroIn 1 2 with value := #v[1], outputValue := #v[2, -1] }

theorem facts_range128 : InputFacts {Flags.copy with range128 := false} xRange128 := by
  apply facts_withRoots
  all_goals try exact roots_one _ _
  all_goals simp [zeroIn, Fin.forall_fin_two, Flags.vcCopy, Flags.copy,
    VC.ProverAssumptions, PP.Transact.conservationInputs, VC.fieldLabelSum, Fin.sum_univ_two,
    val_one', val_two']
  exact ⟨by ring, (val_lt_of_eq _ (by ring)).trans_eq (by norm_num)⟩

theorem range128_caught :
    ¬ PPStatement.T5_Conservation (TAccepts {Flags.copy with range128 := false}) := by
  intro h
  obtain ⟨pub, hacc, hA, hT, -⟩ :=
    accepts_of_facts _ 1 2 (by norm_num) (by norm_num) _ facts_range128
  have h0 := T5_at _ pub hA hT (h 1 2 pub _ (by decide) hacc 0)
  simp [xRange128, withRoots, zeroIn, Fin.sum_univ_two, val_one', val_two'] at h0

/-! ## `tokenCons` off: T5 fails (paid out in a token not spent) -/

/-- One input of value 1 in token 0, one output of value 0, 1 paid out in token 1. -/
def xTokenCons : PP.Main.Transact.Inputs 1 1 F :=
  withRoots {Flags.copy with tokenCons := false}
    { zeroIn 1 1 with value := #v[1], amountOut := 1, tokenIdOut := 1 }

theorem facts_tokenCons : InputFacts {Flags.copy with tokenCons := false} xTokenCons := by
  apply facts_withRoots
  all_goals try exact roots_one _ _
  all_goals simp [zeroIn, Flags.vcCopy, Flags.copy,
    PP.ValueConservation.Spec, PP.Transact.conservationInputs, PP.ValueConservation.labelSum,
    val_one']

theorem tokenCons_caught :
    ¬ PPStatement.T5_Conservation (TAccepts {Flags.copy with tokenCons := false}) := by
  intro h
  obtain ⟨pub, hacc, hA, hT, -⟩ :=
    accepts_of_facts _ 1 1 (by norm_num) (by norm_num) _ facts_tokenCons
  have h0 := T5_at _ pub hA hT (h 1 1 pub _ (by decide) hacc 0)
  simp [xTokenCons, withRoots, zeroIn, val_one'] at h0

/-! ## `perLabel` off: T6 fails (value moved from label 1 to label 0) -/

/-- Inputs (label 0, value 5), (label 1, value 5); outputs (label 0, value 10), (label 1, value 0).
Both input notes at depth 1, at indices 0 and 1. -/
def xPerLabel0 : PP.Main.Transact.Inputs 2 2 F :=
  { zeroIn 2 2 with
    value := #v[5, 5], label := #v[0, 1], outputValue := #v[10, 0], outputLabel := #v[0, 1],
    stateTreeDepth := #v[1, 1], stateLeafIndex := #v[0, 1],
    associationSetTreeDepth := #v[1, 1], associationSetLeafIndex := #v[0, 1] }

/-- Each input note's sibling is the other's leaf. -/
def xPerLabel1 : PP.Main.Transact.Inputs 2 2 F :=
  { xPerLabel0 with
    stateSiblings :=
      #v[(Vector.replicate 22 0).set 0 (stateLeafOf {Flags.copy with perLabel := false} xPerLabel0 1),
        (Vector.replicate 22 0).set 0 (stateLeafOf {Flags.copy with perLabel := false} xPerLabel0 0)]
    associationSetSiblings :=
      #v[(Vector.replicate 18 0).set 0 (poseidon params_t2 #v[xPerLabel0.label[(1 : Fin 2)]]),
        (Vector.replicate 18 0).set 0 (poseidon params_t2 #v[xPerLabel0.label[(0 : Fin 2)]])] }

def xPerLabel : PP.Main.Transact.Inputs 2 2 F :=
  withRoots {Flags.copy with perLabel := false} xPerLabel1

theorem facts_perLabel : InputFacts {Flags.copy with perLabel := false} xPerLabel := by
  apply facts_withRoots
  case hroots =>
    refine Fin.forall_fin_two.mpr ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · exact pair_root (d := 21) (stateLeafOf {Flags.copy with perLabel := false} xPerLabel0 0)
        (stateLeafOf {Flags.copy with perLabel := false} xPerLabel0 1)
    · exact pair_root (d := 17) (poseidon params_t2 #v[xPerLabel0.label[(0 : Fin 2)]])
        (poseidon params_t2 #v[xPerLabel0.label[(1 : Fin 2)]])
  all_goals simp [xPerLabel1, xPerLabel0, zeroIn, Fin.forall_fin_two,
    Flags.vcCopy, Flags.copy, VC.ProverAssumptions, PP.Transact.conservationInputs,
    Fin.sum_univ_two, val_one', val_five', val_ten']
  norm_num

theorem perLabel_caught :
    ¬ PPStatement.T6_LabelFlow (TAccepts {Flags.copy with perLabel := false}) := by
  intro h
  obtain ⟨pub, hacc, -, -, -⟩ :=
    accepts_of_facts _ 2 2 (by norm_num) (by norm_num) _ facts_perLabel
  have hd : PPStatement.DeployedSize 2 2 := by decide
  have h0 := T6_at _ (0 : F) (0 : F) (h 2 2 pub _ hd hacc (0 : F) (0 : F))
  have e1 : xPerLabel.tokenId = 0 := rfl
  have e2 : xPerLabel.value = #v[5, 5] := rfl
  have e3 : xPerLabel.label = #v[0, 1] := rfl
  have e4 : xPerLabel.outputValue = #v[10, 0] := rfl
  have e5 : xPerLabel.outputLabel = #v[0, 1] := rfl
  rw [e1, e2, e3, e4, e5] at h0
  simp [Fin.sum_univ_two, val_five', val_ten'] at h0

/-! ## `leafTag` off: T2 fails (the state leaf is not tagged) -/

/-- The commitment of the all-zero note. -/
def zc : F :=
  poseidon params_t3 #v[poseidon params_t5 #v[poseidon params_t3 #v[0, 0], 0, 0, 0], 0]

theorem leaf_ne : poseidon params_t4 #v[PP.Transact.COMMITMENT_LEAF_TAG, zc, 0] ≠
    poseidon params_t3 #v[zc, 0] := by
  decide +kernel

theorem nodeAt_zero {k : ℕ} (leaf : F) (sibs bits : Vector F k) : nodeAt leaf sibs bits 0 = leaf := by
  simp [nodeAt, foldl_id]

theorem pathOf_depth0 {d : ℕ} (sib : Vector F d) (idx : F) : pathOf sib idx 0 = [] := by
  simp [pathOf]

/-- All inputs zero, one input note, one output note; the roots the circuit's own. -/
def xLeafTag : PP.Main.Transact.Inputs 1 1 F :=
  withRoots {Flags.copy with leafTag := false} (zeroIn 1 1)

theorem facts_leafTag : InputFacts {Flags.copy with leafTag := false} xLeafTag := by
  apply facts_withRoots
  all_goals try exact roots_one _ _
  all_goals simp [zeroIn, Flags.vcCopy, Flags.copy, PP.ValueConservation.Spec,
    PP.Transact.conservationInputs, PP.ValueConservation.labelSum]

theorem leafTag_caught :
    ¬ PPStatement.T2_NotesInState PP.Main.H (TAccepts {Flags.copy with leafTag := false}) := by
  intro h
  obtain ⟨pub, hacc, -, -, hS⟩ :=
    accepts_of_facts _ 1 1 (by norm_num) (by norm_num) _ facts_leafTag
  have h0 := h 1 1 pub _ (by decide) hacc 0
  have hp : ((witOf xLeafTag).inputs 0).statePath = [] := pathOf_depth0 _ _
  have hr : xLeafTag.stateRoot = stateLeafOf {Flags.copy with leafTag := false} (zeroIn 1 1) 0 :=
    nodeAt_zero _ _ _
  rw [hS, hp, hr] at h0
  exact leaf_ne h0


end PP.Mutants.Transact
