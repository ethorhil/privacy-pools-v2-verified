import PP.Top.Path
import PP.Circuit.TransactSoundness

/-!
# Top theorem, transact part: `TransactSound` (T1 to T8)

Against the statement pinned in `lakefile.lean`, for the instantiation of `PP/Main.lean`
(`H`, `TSig`, `pathOf`). `TAccepts n m pub w`: some signal array `s` reads as `pub` and `TSig`
holds for `s` and `w`.

- `spec_of_constraints`: the flat constraints of `PP.Main.Transact.ops` give `PP.Transact.Spec`
  on the evaluated inputs and outputs, by `PP.Transact.soundness` and CLean's
  `Circuit.can_replace_soundness`. The circuit declares no channel with guarantees, so the flat
  guarantees hold in every environment (`fullGuarantees_of_elaborated`, the argument of CLean's
  `FormalCircuitBase.in_channels_or_guarantees_full` for a bare `ElaboratedCircuit`).
- `read_of_accepts`: an accepted pair at a deployed size gives circuit inputs `x` with
  `InputFacts x`, the public and private readings of `SigOf`, and the output hashes (`Read`).
- T1 to T3 by `PP.Top.nodeAt_eq_climb`; T4, T8 by unfolding the statement's hash names; T5 from
  the global sum and token consistency; T6 from the per-label clause; T7 from inheritance. Every
  note carries the circuit's one `tokenId`.
-/

namespace PP.Top

open Specs.Poseidon (BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)
open PP.Main (H pathOf)
open PPStatement (climb TransactPublic TransactWitness DeployedSize)

/-- Acceptance of a transact pair: some signal array reads as `pub` and satisfies `TSig`. -/
def TAccepts (n m : ℕ) (pub : TransactPublic n m) (w : TransactWitness n m) : Prop :=
  ∃ s, TransactPublic.ofSignals n m s = pub ∧ PP.Main.TSig n m s w

/-! ## Flat constraints to `PP.Transact.Spec` -/

section Flat

variable {Input Output : TypeMap} [CircuitType Input] [CircuitType Output]

/-- A circuit whose elaboration declares no channel with guarantees satisfies the flat guarantees
in every environment. -/
theorem fullGuarantees_of_elaborated (main : Var Input PP.Main.F → Circuit PP.Main.F (Var Output PP.Main.F))
    [el : ElaboratedCircuit PP.Main.F Input Output main]
    (hc : el.channelsWithGuarantees = []) (input_var : Var Input PP.Main.F) (n : ℕ)
    (env : Environment PP.Main.F) :
    ((main input_var).operations n).FullGuarantees env := by
  have hfull : ((main input_var).operations n).InChannelsOrGuaranteesFull
      el.channelsWithGuarantees env := by
    have h_sublist := (el.channelsLawful input_var n).1
    have h_guarantees_iff := (el.channelsLawful input_var n).2.1 env
    have h_lawful := (el.channelsLawful input_var n).2.2
    generalize el.channelsWithGuarantees = channels at *
    generalize (main input_var).operations n = ops at *
    simp only [Operations.InChannelsOrGuaranteesFull, Operations.inChannelsOrGuarantees_iff_forall_mem,
      Operations.forall_interactions_iff, Operations.subcircuitChannelsWithGuarantees_subset_iff_forall,
      Operations.subcircuitChannelsLawful_iff_forall] at *
    simp_all only [implies_true, true_and]
    intro ⟨n, s⟩ s_mem i i_mem
    have h_guarantees_iff := (h_lawful ⟨n, s⟩ s_mem).1 env
    rw [FlatOperation.inChannelsOrGuarantees_iff_forall_mem] at h_guarantees_iff
    specialize h_guarantees_iff i i_mem
    tauto
  rw [hc] at hfull
  intro i hi
  rcases hfull i hi with h | h
  · simp at h
  · exact h

open PP.Main.Transact in
theorem spec_of_constraints {n m : ℕ} [NeZero n] [NeZero m] (hsize : n + m < 2^64)
    (env : Environment PP.Main.F) (h : (ops n m hsize).ConstraintsHold env) :
    PP.Transact.Spec (eval env (inputVars n m)) (eval env (outputVars n m hsize)) := by
  have hg : (ops n m hsize).FullGuarantees env :=
    fullGuarantees_of_elaborated _ (el := PP.Transact.elaborated hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt) rfl (inputVars n m) (numInputs n m) env
  have hs := Circuit.can_replace_soundness h hg
  have h1 := (PP.Transact.soundness hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt
    (by norm_num [stateDepth]) (by norm_num [keystoreDepth])
    (by norm_num [keystoreDepth, aspDepth]) (numInputs n m) env (inputVars n m) _ rfl trivial hs).1
  beta_reduce at h1
  have ho : outputVars n m hsize = ElaboratedCircuit.output
      (PP.Transact.main hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt) (inputVars n m)
      (numInputs n m) :=
    (PP.Transact.elaborated hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt).output_eq _ _
  rw [ho]
  exact h1

end Flat

/-! ## Reading an accepted pair -/

/-- What an accepted transact pair says about the circuit inputs `x`. -/
structure Read {n m : ℕ} (pub : TransactPublic n m) (w : TransactWitness n m)
    (x : PP.Main.Transact.Inputs n m PP.Main.F) : Prop where
  facts : PP.Transact.InputFacts x
  stateRoot : x.stateRoot = pub.stateRoot
  keystoreRoot : x.keystoreRoot = pub.keystoreRoot
  aspRoot : x.associationSetRoot = pub.aspRoot
  amountOut : x.amountOut = pub.amountOut
  tokenIdOut : x.tokenIdOut = pub.tokenIdOut
  owner : x.ownerAddress = w.owner
  nk : x.privateNullifyingKey = w.nullifyingKey
  rk : x.privateRevocableKey = w.revocableKey
  keystorePath : pathOf x.keystoreSiblings x.keystoreLeafIndex x.keystoreTreeDepth = w.keystorePath
  inputs : ∀ i : Fin n, w.inputs i =
    { secret := x.noteSecret[i], value := x.value[i], token := x.tokenId,
      label := x.label[i], timestamp := x.timestamp[i],
      statePath := pathOf x.stateSiblings[i] x.stateLeafIndex[i] x.stateTreeDepth[i],
      aspPath := pathOf x.associationSetSiblings[i] x.associationSetLeafIndex[i]
        x.associationSetTreeDepth[i] }
  outputs : ∀ j : Fin m, w.outputs j =
    { addrHash := x.outputNoteAddressHash[j], token := x.tokenId, value := x.outputValue[j],
      label := x.outputLabel[j] }
  nullifiers : ∀ i : Fin n, pub.nullifierHashes i =
    poseidon params_t3 #v[x.privateNullifyingKey, PP.Transact.inputCommitmentOf x i]
  commitments : ∀ j : Fin m, pub.outputCommitments j = PP.Transact.outputCommitmentOf x j

theorem read_of_accepts {n m : ℕ} (hd : DeployedSize n m) {pub : TransactPublic n m}
    {w : TransactWitness n m} (h : TAccepts n m pub w) :
    ∃ x : PP.Main.Transact.Inputs n m PP.Main.F, Read pub w x := by
  obtain ⟨s, rfl, hT⟩ := h
  have hc : 0 < n ∧ 0 < m ∧ n + m < 2^64 :=
    ⟨by omega, by omega, lt_of_le_of_lt (by omega : n + m ≤ 10) (by norm_num)⟩
  unfold PP.Main.TSig at hT
  rw [dite_eq_left_of_eq_true (eq_true hc)] at hT
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨env, hC, hIn, hOut⟩ := hT
  obtain ⟨hF, hN, hO⟩ := spec_of_constraints hc.2.2 env hC
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, h12⟩ := hIn
  exact ⟨_, hF, h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12,
    fun i => (hOut.1 i).symm.trans (hN i), fun j => (hOut.2 j).symm.trans (hO j)⟩

/-! ## The hash names -/

section Hashes

variable {n m : ℕ} {pub : TransactPublic n m} {w : TransactWitness n m}
  {x : PP.Main.Transact.Inputs n m PP.Main.F}

theorem inCommitment_eq (r : Read pub w x) (i : Fin n) :
    w.inCommitment H i = PP.Transact.inputCommitmentOf x i := by
  unfold TransactWitness.inCommitment
  rw [r.inputs i, ← r.owner]
  rfl

theorem outCommitment_eq (r : Read pub w x) (j : Fin m) :
    w.outCommitment H j = PP.Transact.outputCommitmentOf x j := by
  unfold TransactWitness.outCommitment
  rw [r.outputs j]
  rfl

theorem ownerLeaf_eq (r : Read pub w x) :
    w.ownerLeaf H = PP.Transact.keystoreLeafOf x := by
  unfold TransactWitness.ownerLeaf
  rw [← r.owner, ← r.nk, ← r.rk]
  rfl

theorem commitmentLeaf_eq (r : Read pub w x) (i : Fin n) :
    PPStatement.commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp =
      PP.Transact.stateLeafOf x i := by
  rw [inCommitment_eq r i, r.inputs i]
  rfl

end Hashes

/-! ## T1 to T8 -/

section Props

variable {n m : ℕ} {pub : TransactPublic n m} {w : TransactWitness n m}
  {x : PP.Main.Transact.Inputs n m PP.Main.F}

theorem t1 (r : Read pub w x) : climb H.h2 (w.ownerLeaf H) w.keystorePath = pub.keystoreRoot := by
  obtain ⟨-, -, hkd, -, hroot, -⟩ := r.facts
  exact (congrArg₂ (climb H.h2) (ownerLeaf_eq r) r.keystorePath.symm).trans
    ((nodeAt_eq_climb _ _ _ _ hkd).symm.trans (hroot.symm.trans r.keystoreRoot))

theorem t2 (r : Read pub w x) (i : Fin n) :
    climb H.h2 (PPStatement.commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp)
      (w.inputs i).statePath = pub.stateRoot := by
  obtain ⟨-, -, -, -, -, hin, -⟩ := r.facts
  obtain ⟨hds, -, -, -, hroot, -⟩ := hin i
  have hp : (w.inputs i).statePath =
      pathOf x.stateSiblings[i] x.stateLeafIndex[i] x.stateTreeDepth[i] := by
    rw [r.inputs i]
  exact (congrArg₂ (climb H.h2) (commitmentLeaf_eq r i) hp).trans
    ((nodeAt_eq_climb _ _ _ _ hds).symm.trans (hroot.symm.trans r.stateRoot))

theorem t3 (r : Read pub w x) (i : Fin n) :
    climb H.h2 (PPStatement.labelHash H (w.inputs i).label) (w.inputs i).aspPath = pub.aspRoot := by
  obtain ⟨-, -, -, -, -, hin, -⟩ := r.facts
  obtain ⟨-, hda, -, -, -, -, hroot⟩ := hin i
  have hl : PPStatement.labelHash H (w.inputs i).label = poseidon params_t2 #v[x.label[i]] := by
    rw [r.inputs i]
    rfl
  have hp : (w.inputs i).aspPath = pathOf x.associationSetSiblings[i]
      x.associationSetLeafIndex[i] x.associationSetTreeDepth[i] := by
    rw [r.inputs i]
  exact (congrArg₂ (climb H.h2) hl hp).trans
    ((nodeAt_eq_climb _ _ _ _ hda).symm.trans (hroot.symm.trans r.aspRoot))

theorem t4 (r : Read pub w x) (i : Fin n) :
    pub.nullifierHashes i = PPStatement.nullifierHash H w.nullifyingKey (w.inCommitment H i) := by
  rw [inCommitment_eq r i, ← r.nk]
  exact r.nullifiers i

theorem t8 (r : Read pub w x) (j : Fin m) : pub.outputCommitments j = w.outCommitment H j := by
  rw [outCommitment_eq r j]
  exact r.commitments j

theorem inSum_pos (r : Read pub w x) {τ : PPStatement.F} (ht : x.tokenId = τ) :
    w.inSum τ = ∑ i : Fin n, x.value[i].val := by
  unfold TransactWitness.inSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.inputs i]
  exact ite_eq_left ht

theorem inSum_neg (r : Read pub w x) {τ : PPStatement.F} (ht : ¬ x.tokenId = τ) :
    w.inSum τ = 0 := by
  unfold TransactWitness.inSum
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [r.inputs i]
  exact ite_eq_right ht

theorem outSum_pos (r : Read pub w x) {τ : PPStatement.F} (ht : x.tokenId = τ) :
    w.outSum τ = ∑ j : Fin m, x.outputValue[j].val := by
  unfold TransactWitness.outSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [r.outputs j]
  exact ite_eq_left ht

theorem outSum_neg (r : Read pub w x) {τ : PPStatement.F} (ht : ¬ x.tokenId = τ) :
    w.outSum τ = 0 := by
  unfold TransactWitness.outSum
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [r.outputs j]
  exact ite_eq_right ht

theorem t5 (r : Read pub w x) (τ : PPStatement.F) :
    w.inSum τ = w.outSum τ + (if pub.tokenIdOut = τ then pub.amountOut.val else 0) := by
  obtain ⟨-, -, -, -, -, -, -, hVC, htok⟩ := r.facts
  obtain ⟨-, -, -, hsum, -, -⟩ := hVC
  have hsum' : (∑ i : Fin n, x.value[i].val) =
      (∑ j : Fin m, x.outputValue[j].val) + x.amountOut.val := hsum
  have hv : x.amountOut = 0 → x.amountOut.val = 0 := fun ha => by rw [ha]; exact ZMod.val_zero
  rw [← r.amountOut, ← r.tokenIdOut]
  by_cases ht : x.tokenId = τ
  · rw [inSum_pos r ht, outSum_pos r ht, hsum']
    congr 1
    by_cases ha : x.amountOut = 0
    · split_ifs
      · rfl
      · exact hv ha
    · exact (ite_eq_left ((htok ha).symm.trans ht)).symm
  · rw [inSum_neg r ht, outSum_neg r ht, zero_add]
    split_ifs with h
    · by_cases ha : x.amountOut = 0
      · exact (hv ha).symm
      · exact absurd ((htok ha).trans h) ht
    · rfl

theorem outSumL_pos (r : Read pub w x) {τ : PPStatement.F} (ht : x.tokenId = τ) (ℓ : PPStatement.F) :
    w.outSumL τ ℓ = PP.ValueConservation.labelSum x.outputValue x.outputLabel ℓ := by
  unfold TransactWitness.outSumL PP.ValueConservation.labelSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [r.outputs j]
  by_cases hl : x.outputLabel[j] = ℓ
  · exact (ite_eq_left ⟨ht, hl⟩).trans (ite_eq_left hl).symm
  · exact (ite_eq_right fun h => hl h.2).trans (ite_eq_right hl).symm

theorem inSumL_pos (r : Read pub w x) {τ : PPStatement.F} (ht : x.tokenId = τ) (ℓ : PPStatement.F) :
    w.inSumL τ ℓ = PP.ValueConservation.labelSum x.value x.label ℓ := by
  unfold TransactWitness.inSumL PP.ValueConservation.labelSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.inputs i]
  by_cases hl : x.label[i] = ℓ
  · exact (ite_eq_left ⟨ht, hl⟩).trans (ite_eq_left hl).symm
  · exact (ite_eq_right fun h => hl h.2).trans (ite_eq_right hl).symm

theorem outSumL_neg (r : Read pub w x) {τ : PPStatement.F} (ht : ¬ x.tokenId = τ) (ℓ : PPStatement.F) :
    w.outSumL τ ℓ = 0 := by
  unfold TransactWitness.outSumL
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [r.outputs j]
  exact ite_eq_right fun h => ht h.1

theorem t6 (r : Read pub w x) (τ ℓ : PPStatement.F) : w.outSumL τ ℓ ≤ w.inSumL τ ℓ := by
  obtain ⟨-, -, -, -, -, -, -, hVC, -⟩ := r.facts
  obtain ⟨-, -, -, -, hlab, -⟩ := hVC
  by_cases ht : x.tokenId = τ
  · rw [outSumL_pos r ht, inSumL_pos r ht]
    by_cases hℓ : ∃ o : Fin m, x.outputLabel[o] = ℓ
    · obtain ⟨o, rfl⟩ := hℓ
      exact hlab o
    · have h0 : PP.ValueConservation.labelSum x.outputValue x.outputLabel ℓ = 0 := by
        unfold PP.ValueConservation.labelSum
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hℓ ⟨j, h⟩
      rw [h0]
      exact Nat.zero_le _
  · rw [outSumL_neg r ht]
    exact Nat.zero_le _

theorem t7 (r : Read pub w x) (j : Fin m) : ∃ i : Fin n, (w.outputs j).label = (w.inputs i).label := by
  obtain ⟨-, -, -, -, -, -, -, hVC, -⟩ := r.facts
  obtain ⟨-, -, -, -, -, hinh⟩ := hVC
  obtain ⟨i, hi⟩ := hinh j
  refine ⟨i, ?_⟩
  rw [r.outputs j, r.inputs i]
  exact hi.symm

end Props

/-- Soundness of the transact copy: T1 to T8 at every deployed size. -/
theorem transactSound : PPStatement.TransactSound H TAccepts where
  t1 n m pub w hd h := by obtain ⟨x, r⟩ := read_of_accepts hd h; exact t1 r
  t2 n m pub w hd h := by obtain ⟨x, r⟩ := read_of_accepts hd h; exact t2 r
  t3 n m pub w hd h := by obtain ⟨x, r⟩ := read_of_accepts hd h; exact t3 r
  t4 n m pub w hd h := by obtain ⟨x, r⟩ := read_of_accepts hd h; exact t4 r
  t5 n m pub w hd h := by obtain ⟨x, r⟩ := read_of_accepts hd h; exact t5 r
  t6 n m pub w hd h := by obtain ⟨x, r⟩ := read_of_accepts hd h; exact t6 r
  t7 n m pub w hd h := by obtain ⟨x, r⟩ := read_of_accepts hd h; exact t7 r
  t8 n m pub w hd h := by obtain ⟨x, r⟩ := read_of_accepts hd h; exact t8 r

end PP.Top
