import PP.Mutants.TransactFlags
import PP.Top.TransactComplete

/-!
# Transact mutants: an honest prover of the mutant is accepted

`flat_complete fl`: inputs meeting `InputFacts fl` have an environment that holds them and
satisfies the flat constraints of `ops fl`. Adapted from `PP/Circuit/TransactCompleteness.lean`
and `PP/Top/TransactComplete.lean`.

- `inputNote_complete`, `outputNote_complete`, `completeness`: the copy's completeness
  (`PP/Circuit/TransactCompleteness.lean`), one lemma per value of the flags that change the
  constraint list (`inputNote_complete_fff` ... for `depth6`, `range128`, `leafTag`;
  `completeness_ff` ... for `vcCopy`, `tokenCons`), each in the copy's form, and a dispatcher
  that cases on the flags. The shared steps are local macros.
- `computableWitnesses`: as `PP.Top.TransactComplete`, split the same way.
- `requirementsChannelsLawful`: no subcircuit declares requirement channels and no operation of
  the two loop bodies interacts with a channel (`inputNote_scr`, `inputNote_sc`, `inputNote_ireq`
  and the output versions), which settles the three clauses.
- `base`: the flagged main at the deployed depths as a `FormalCircuitBase` (no `Spec`, so no
  soundness obligation); `flat_complete` repeats the argument of CLean's
  `GeneralFormalCircuit.exists_constraintsHold` with `completeness` in place of the bundle field.
-/

namespace PP.Mutants.Transact

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)
open PP.Transact (Inputs Outputs CC poseidon3_eq poseidon4_eq two_pow_6_lt two_pow_7_lt)
open PP.Top.TransactComplete (CWc forAll_guard)

variable {nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth : ℕ}

/-! ## Completeness -/

set_option hygiene false in
/-- The simp step of `inputNote_complete`, after the three flags are fixed. -/
macro "inote_simp" : tactic => `(tactic| (
  simp only [stateLeafOf, hl, ↓reduceIte, Bool.false_eq_true] at hSR
  simp +instances only [CC, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    circuit_norm, Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
    Circomlib.Poseidon.Spec, PP.NoteCommitment.Spec, PP.BinaryMerkleRoot.Spec,
    PP.BinaryMerkleRoot.ProverAssumptions] at h hE ⊢
  simp only [hE] at h ⊢))

set_option hygiene false in
/-- The copy's intermediate facts in `inputNote_complete`. -/
macro "inote_pre" : tactic => `(tactic| (
  have hsv : ZMod.val (stateMaxDepth : F) = stateMaxDepth :=
    ZMod.val_natCast_of_lt (by have := two_pow_6_lt; omega)
  have hav : ZMod.val (associationSetMaxDepth : F) = associationSetMaxDepth :=
    ZMod.val_natCast_of_lt (by have := two_pow_6_lt; omega)
  rw [hsv] at hLe1
  rw [hav] at hLe2
  have hD6s := lt_of_le_of_lt hSd' hSd
  have hD6a := lt_of_le_of_lt hAd' hAd
  have hle1 := hLe1 ⟨hD6s, hSd⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hSd')] at hle1
  have hle2 := hLe2 ⟨hD6a, hAd⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hAd')] at hle2
  obtain ⟨-, hR1⟩ := hB1 hSI
  rw [ite_eq_left_of_eq_true _ _ (eq_true hSd')] at hR1
  obtain ⟨-, hR2⟩ := hB2 hAI
  rw [ite_eq_left_of_eq_true _ _ (eq_true hAd')] at hR2
  have hNA' := hNA.trans (poseidon3_eq rfl)
  have hC' := hC.trans (poseidon3_eq rfl)
  have hC'' := hC'.trans (congrArg (fun z => poseidon params_t3
    #v[PP.NoteCommitment.precommitmentOf z _ _ _, _]) (Eq.trans (congrArg env.get (by omega)) hNA'))))

set_option hygiene false in
/-- The state root, tagged leaf `Poseidon(3)(TAG, c, ts)`. -/
macro "inote_root4" : tactic => `(tactic| (
  have hTL' := hTL.trans (poseidon4_eq rfl)
  have hL := hTL'.trans (congrArg (fun z => poseidon params_t4 #v[_, z, _])
    (Eq.trans (congrArg env.get (by omega)) hC''))
  refine Eq.trans (congrArg env.get (by omega)) (hR1.trans (Eq.trans ?_ hSR.symm))
  exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z _ _ _)
    (Eq.trans (congrArg env.get (by omega)) hL)))

set_option hygiene false in
/-- The state root, untagged leaf `Poseidon(2)(c, ts)`. -/
macro "inote_root3" : tactic => `(tactic| (
  have hTL' := hTL.trans (poseidon3_eq rfl)
  have hL := hTL'.trans (congrArg (fun z => poseidon params_t3 #v[z, _])
    (Eq.trans (congrArg env.get (by omega)) hC''))
  refine Eq.trans (congrArg env.get (by omega)) (hR1.trans (Eq.trans ?_ hSR.symm))
  exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z _ _ _)
    (Eq.trans (congrArg env.get (by omega)) hL)))

set_option hygiene false in
/-- The association-set root. -/
macro "inote_aroot" : tactic => `(tactic| (
  have e1 := hR2.trans (congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z _ _ _)
    (Eq.trans (congrArg env.get (by omega)) hLH))
  have e2 := e1.trans hAR.symm
  exact Eq.trans (congrArg env.get (by omega)) e2))

theorem inputNote_complete_fff (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = false)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  inote_simp
  obtain ⟨hLe1, -, hLe2, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
  inote_pre
  refine ⟨⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2, hSI, ?_, hAI, ?_⟩
  · inote_root3
  · inote_aroot

theorem inputNote_complete_fft (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = false)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  inote_simp
  obtain ⟨hLe1, -, hLe2, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
  inote_pre
  refine ⟨⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2, hSI, ?_, hAI, ?_⟩
  · inote_root4
  · inote_aroot

theorem inputNote_complete_ftf (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = true)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  inote_simp
  obtain ⟨hLe1, -, hLe2, -, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
  inote_pre
  refine ⟨⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2, hV hr, hSI, ?_, hAI, ?_⟩
  · inote_root3
  · inote_aroot

theorem inputNote_complete_ftt (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = true)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  inote_simp
  obtain ⟨hLe1, -, hLe2, -, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
  inote_pre
  refine ⟨⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2, hV hr, hSI, ?_, hAI, ?_⟩
  · inote_root4
  · inote_aroot

theorem inputNote_complete_tff (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = false)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  inote_simp
  obtain ⟨-, hLe1, -, hLe2, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
  inote_pre
  refine ⟨hD6s, ⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2, hSI, ?_, hAI, ?_⟩
  · inote_root3
  · inote_aroot

theorem inputNote_complete_tft (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = false)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  inote_simp
  obtain ⟨-, hLe1, -, hLe2, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
  inote_pre
  refine ⟨hD6s, ⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2, hSI, ?_, hAI, ?_⟩
  · inote_root4
  · inote_aroot

theorem inputNote_complete_ttf (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = true)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  inote_simp
  obtain ⟨-, hLe1, -, hLe2, -, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
  inote_pre
  refine ⟨hD6s, ⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2, hV hr, hSI, ?_, hAI, ?_⟩
  · inote_root3
  · inote_aroot

theorem inputNote_complete_ttt (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = true)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  inote_simp
  obtain ⟨-, hLe1, -, hLe2, -, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
  inote_pre
  refine ⟨hD6s, ⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2, hV hr, hSI, ?_, hAI, ?_⟩
  · inote_root4
  · inote_aroot

theorem inputNote_complete (fl : Flags) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote fl hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote fl hS hA input i off).2 := by
  cases h6 : fl.depth6 <;> cases hr : fl.range128 <;> cases hl : fl.leafTag <;>
  first
    | exact inputNote_complete_fff fl h6 hr hl hS hA hSd hAd env input iv hE hI i off h
    | exact inputNote_complete_fft fl h6 hr hl hS hA hSd hAd env input iv hE hI i off h
    | exact inputNote_complete_ftf fl h6 hr hl hS hA hSd hAd env input iv hE hI i off h
    | exact inputNote_complete_ftt fl h6 hr hl hS hA hSd hAd env input iv hE hI i off h
    | exact inputNote_complete_tff fl h6 hr hl hS hA hSd hAd env input iv hE hI i off h
    | exact inputNote_complete_tft fl h6 hr hl hS hA hSd hAd env input iv hE hI i off h
    | exact inputNote_complete_ttf fl h6 hr hl hS hA hSd hAd env input iv hE hI i off h
    | exact inputNote_complete_ttt fl h6 hr hl hS hA hSd hAd env input iv hE hI i off h

theorem outputNote_complete (fl : Flags) (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts fl iv)
    (j : Fin mOutputs) (off : ℕ) :
    Operations.forAllNoOffset (CC env) (outputNote fl input j off).2 := by
  have hV := hI.2.2.2.2.2.2.1 j
  simp only [Fin.getElem_fin] at hV
  cases hr : fl.range128 <;>
  simp +instances only [CC, outputNote, gate, hr, ↓reduceIte, Bool.false_eq_true, circuit_norm,
    Circomlib.Num2Bits.circuit, PP.NoteCommitment.circuit] at hE ⊢
  all_goals simp only [hE]
  all_goals exact hV hr

set_option hygiene false in
/-- `circuit_proof_start` and the copy's reading of the inputs. -/
macro "main_start" : tactic => `(tactic| (
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, Circomlib.IsZero.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
    gate, hv, htc, Bool.false_eq_true]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23, e24, e25, e26⟩ := h_input
  have hE : eval env.toEnvironment
      (⟨input_var_stateRoot, input_var_keystoreRoot, input_var_associationSetRoot,
        input_var_amountOut, input_var_tokenIdOut, input_var_context, input_var_ownerAddress,
        input_var_privateNullifyingKey, input_var_privateRevocableKey, input_var_keystoreLeafIndex,
        input_var_keystoreSiblings, input_var_keystoreTreeDepth, input_var_noteSecret,
        input_var_value, input_var_label, input_var_tokenId, input_var_stateLeafIndex,
        input_var_stateSiblings, input_var_stateTreeDepth, input_var_associationSetLeafIndex,
        input_var_associationSetSiblings, input_var_associationSetTreeDepth, input_var_timestamp,
        input_var_outputNoteAddressHash, input_var_outputValue, input_var_outputLabel⟩ :
        Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F) =
      ⟨input_stateRoot, input_keystoreRoot, input_associationSetRoot, input_amountOut,
        input_tokenIdOut, input_context, input_ownerAddress, input_privateNullifyingKey,
        input_privateRevocableKey, input_keystoreLeafIndex, input_keystoreSiblings,
        input_keystoreTreeDepth, input_noteSecret, input_value, input_label, input_tokenId,
        input_stateLeafIndex, input_stateSiblings, input_stateTreeDepth,
        input_associationSetLeafIndex, input_associationSetSiblings,
        input_associationSetTreeDepth, input_timestamp, input_outputNoteAddressHash,
        input_outputValue, input_outputLabel⟩ := by
    simp only [circuit_norm, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
      e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26]
  have hI := h_assumptions
  obtain ⟨hTok, hTokO, hKD, hKI, hKR, -, -, hVC, hTC⟩ := h_assumptions))

set_option hygiene false in
/-- The copy's intermediate facts in `completeness`. -/
macro "main_pre" : tactic => `(tactic| (
  simp only [Circomlib.Poseidon.Spec, PP.KeystoreLeaf.Spec, PP.BinaryMerkleRoot.Spec,
    PP.BinaryMerkleRoot.ProverAssumptions] at hAuth hLeaf hBMR ⊢
  have hmv : ZMod.val (keystoreMaxDepth : F) = keystoreMaxDepth :=
    ZMod.val_natCast_of_lt (by have := two_pow_6_lt; omega)
  have hD6 := lt_of_le_of_lt hKD hKd
  rw [hmv] at hLe
  have hle := hLe ⟨hD6, hKd⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hKD)] at hle
  obtain ⟨-, hRoot⟩ := hBMR hKI
  rw [ite_eq_left_of_eq_true _ _ (eq_true hKD)] at hRoot
  have hL := hLeaf.trans (congrArg (fun z => poseidon params_t4
    #v[input_ownerAddress, PP.KeystoreLeaf.nullifyingKeyHashOf input_privateNullifyingKey, z]) hAuth)
  simp only [PP.Transact.keystoreLeafOf] at hKR
  first | rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hVC | rw [if_neg (by simp [hv])] at hVC))

set_option hygiene false in
/-- The keystore root. -/
macro "main_kroot" : tactic => `(tactic| (
  refine Eq.trans (congrArg env.get (by omega)) (hRoot.trans (Eq.trans ?_ hKR.symm))
  exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z input_keystoreSiblings
    (Utils.Bits.fieldToBits keystoreMaxDepth input_keystoreLeafIndex)
    (ZMod.val input_keystoreTreeDepth)) (Eq.trans (congrArg env.get (by omega)) hL)))

set_option hygiene false in
/-- The token consistency. -/
macro "main_tc" : tactic => `(tactic| (
  rcases eq_or_ne input_amountOut 0 with h0 | h0
  · rw [Eq.trans (congrArg env.get (by omega)) hIsZ, ite_eq_left_of_eq_true _ _ (eq_true h0),
      sub_self, mul_zero]
  · rw [show input_tokenId = input_tokenIdOut from hTC htc h0, sub_self, zero_mul]))

theorem completeness_ff (fl : Flags) (hv : fl.vcCopy = false) (htc : fl.tokenCons = false)
    [NeZero nInputs] [NeZero mOutputs]
    (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hKd : keystoreMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6) :
    GeneralFormalCircuit.Completeness F
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA)
      (fun input _ _ => InputFacts fl input) (fun _ _ _ => True) := by
  main_start
  obtain ⟨-, -, hAuth, hLeaf, hBMR, -, hLe, hIn, -, -, hIsZ, hCtx⟩ := h_env
  main_pre
  refine ⟨hTok, hTokO, hKI, ?_, hD6, ⟨hD6, by rw [hmv]; exact hKd⟩, hle,
    fun i => inputNote_complete fl hS hA hSd hAd env _ _ hE hI i _ (hIn i),
    fun j => outputNote_complete fl env _ _ hE hI j _, hVC, hCtx⟩
  · main_kroot

theorem completeness_ft (fl : Flags) (hv : fl.vcCopy = false) (htc : fl.tokenCons = true)
    [NeZero nInputs] [NeZero mOutputs]
    (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hKd : keystoreMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6) :
    GeneralFormalCircuit.Completeness F
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA)
      (fun input _ _ => InputFacts fl input) (fun _ _ _ => True) := by
  main_start
  obtain ⟨-, -, hAuth, hLeaf, hBMR, -, hLe, hIn, -, -, hIsZ, hCtx⟩ := h_env
  main_pre
  refine ⟨hTok, hTokO, hKI, ?_, hD6, ⟨hD6, by rw [hmv]; exact hKd⟩, hle,
    fun i => inputNote_complete fl hS hA hSd hAd env _ _ hE hI i _ (hIn i),
    fun j => outputNote_complete fl env _ _ hE hI j _, hVC, ?_, hCtx⟩
  · main_kroot
  · main_tc

theorem completeness_tf (fl : Flags) (hv : fl.vcCopy = true) (htc : fl.tokenCons = false)
    [NeZero nInputs] [NeZero mOutputs]
    (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hKd : keystoreMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6) :
    GeneralFormalCircuit.Completeness F
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA)
      (fun input _ _ => InputFacts fl input) (fun _ _ _ => True) := by
  main_start
  obtain ⟨-, -, hAuth, hLeaf, hBMR, -, hLe, hIn, -, -, hIsZ, hCtx⟩ := h_env
  main_pre
  refine ⟨hTok, hTokO, hKI, ?_, hD6, ⟨hD6, by rw [hmv]; exact hKd⟩, hle,
    fun i => inputNote_complete fl hS hA hSd hAd env _ _ hE hI i _ (hIn i),
    fun j => outputNote_complete fl env _ _ hE hI j _, hVC, hCtx⟩
  · main_kroot

theorem completeness_tt (fl : Flags) (hv : fl.vcCopy = true) (htc : fl.tokenCons = true)
    [NeZero nInputs] [NeZero mOutputs]
    (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hKd : keystoreMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6) :
    GeneralFormalCircuit.Completeness F
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA)
      (fun input _ _ => InputFacts fl input) (fun _ _ _ => True) := by
  main_start
  obtain ⟨-, -, hAuth, hLeaf, hBMR, -, hLe, hIn, -, -, hIsZ, hCtx⟩ := h_env
  main_pre
  refine ⟨hTok, hTokO, hKI, ?_, hD6, ⟨hD6, by rw [hmv]; exact hKd⟩, hle,
    fun i => inputNote_complete fl hS hA hSd hAd env _ _ hE hI i _ (hIn i),
    fun j => outputNote_complete fl env _ _ hE hI j _, hVC, ?_, hCtx⟩
  · main_kroot
  · main_tc

/-- Completeness of the flagged Transact: inputs meeting `InputFacts fl` have a witness. -/
theorem completeness (fl : Flags) [NeZero nInputs] [NeZero mOutputs]
    (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hKd : keystoreMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6) :
    GeneralFormalCircuit.Completeness F
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA)
      (fun input _ _ => InputFacts fl input) (fun _ _ _ => True) := by
  cases hv : fl.vcCopy <;> cases htc : fl.tokenCons <;>
  first
    | exact completeness_ff fl hv htc hsize hS hK hA hSd hKd hAd
    | exact completeness_ft fl hv htc hsize hS hK hA hSd hKd hAd
    | exact completeness_tf fl hv htc hsize hS hK hA hSd hKd hAd
    | exact completeness_tt fl hv htc hsize hS hK hA hSd hKd hAd

/-! ## The bundle obligations -/

set_option hygiene false in
/-- No subcircuit of the Transact pieces declares requirement channels (the defaults). -/
macro "cwr_facts" : tactic => `(tactic| (
  have hN6 : (Circomlib.Num2Bits.circuit 6 two_pow_6_lt).channelsWithRequirements = [] := rfl
  have hN128 : (Circomlib.Num2Bits.circuit 128 two_pow_128_lt).channelsWithRequirements = [] := rfl
  have hN160 : (Circomlib.Num2Bits.circuit 160 two_pow_160_lt).channelsWithRequirements = [] := rfl
  have hLq : (Circomlib.LessEqThan.circuit 6 two_pow_7_lt).channelsWithRequirements = [] := rfl
  have hB : ∀ (d : ℕ) (h : 2^d < BN254_PRIME),
      (PP.BinaryMerkleRoot.circuit d h).channelsWithRequirements = [] := fun _ _ => rfl
  have h2 : (Circomlib.Poseidon.circuit params_t2).channelsWithRequirements = [] := rfl
  have h3 : (Circomlib.Poseidon.circuit params_t3).channelsWithRequirements = [] := rfl
  have h4 : (Circomlib.Poseidon.circuit params_t4).channelsWithRequirements = [] := rfl
  have hP2 : Circomlib.Poseidon.Poseidon2.circuit.channelsWithRequirements = [] := rfl
  have hP3 : Circomlib.Poseidon.Poseidon3.circuit.channelsWithRequirements = [] := rfl
  have hNC : PP.NoteCommitment.circuit.channelsWithRequirements = [] := rfl))

theorem inputNote_scr (fl : Flags) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) :
    Operations.subcircuitChannelsWithRequirements (inputNote fl hS hA input i off).2 = [] := by
  cwr_facts
  obtain ⟨lt, d6, r, ih, pl, tc⟩ := fl
  cases lt <;> cases d6 <;> cases r <;>
  simp only [inputNote, gate, circuit_norm, ↓reduceIte, Bool.false_eq_true, hN6, hN128, hN160, hLq, hB, h2, h3,
    h4, hP2, hP3, hNC, List.nil_append, List.append_nil] <;> try simp

theorem inputNote_sc (fl : Flags) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) :
    Operations.shallowChannels (inputNote fl hS hA input i off).2 = [] := by
  obtain ⟨lt, d6, r, ih, pl, tc⟩ := fl
  cases lt <;> cases d6 <;> cases r <;>
  simp only [inputNote, gate, circuit_norm, ↓reduceIte, Bool.false_eq_true, List.nil_append,
    List.append_nil] <;> try simp

theorem inputNote_ireq (fl : Flags) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env : Environment F) :
    Operations.forAllNoOffset ({ interact := fun i => i.Requirements env } : ConditionNoOffset F)
      (inputNote fl hS hA input i off).2 := by
  obtain ⟨lt, d6, r, ih, pl, tc⟩ := fl
  cases lt <;> cases d6 <;> cases r <;>
  simp only [inputNote, gate, circuit_norm, ↓reduceIte, Bool.false_eq_true] <;> try simp

theorem outputNote_scr (fl : Flags)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (off : ℕ) :
    Operations.subcircuitChannelsWithRequirements (outputNote fl input j off).2 = [] := by
  cwr_facts
  obtain ⟨lt, d6, r, ih, pl, tc⟩ := fl
  cases r <;>
  simp only [outputNote, gate, circuit_norm, ↓reduceIte, Bool.false_eq_true, hN128, hNC,
    List.nil_append, List.append_nil] <;> try simp

theorem outputNote_sc (fl : Flags)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (off : ℕ) :
    Operations.shallowChannels (outputNote fl input j off).2 = [] := by
  obtain ⟨lt, d6, r, ih, pl, tc⟩ := fl
  cases r <;>
  simp only [outputNote, gate, circuit_norm, ↓reduceIte, Bool.false_eq_true, List.nil_append,
    List.append_nil] <;> try simp

theorem outputNote_ireq (fl : Flags)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (off : ℕ) (env : Environment F) :
    Operations.forAllNoOffset ({ interact := fun i => i.Requirements env } : ConditionNoOffset F)
      (outputNote fl input j off).2 := by
  obtain ⟨lt, d6, r, ih, pl, tc⟩ := fl
  cases r <;>
  simp only [outputNote, gate, circuit_norm, ↓reduceIte, Bool.false_eq_true] <;> try simp

theorem requirementsChannelsLawful_ff (fl : Flags) (hv : fl.vcCopy = false) (htc : fl.tokenCons = false)
    [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (offset : ℕ) :
    ((main fl hsize hS hK hA input).operations offset).RequirementsChannelsLawful
      (elaborated fl hsize hS hK hA).channelsWithGuarantees [] := by
  cwr_facts
  have hKL : PP.KeystoreLeaf.circuit.channelsWithRequirements = [] := rfl
  have hIZ : (Circomlib.IsZero.circuit (p := BN254_PRIME)).channelsWithRequirements = [] := rfl
  have hVCc : (VC.circuit fl hsize).channelsWithRequirements = [] := rfl
  have hVCo : (PP.ValueConservation.circuit hsize).channelsWithRequirements = [] := rfl
  simp only [circuit_norm, seval, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · simp only [inputNote_scr, outputNote_scr, hN6, hN128, hN160, hLq, hB, h2, h3, h4, hP2, hP3, hNC, hKL, hIZ,
      hVCc, hVCo]
    simp
  · intro ch hch
    simp only [inputNote_sc, outputNote_sc] at hch
    simp at hch
  · intro env _
    simp only [inputNote_ireq, outputNote_ireq, implies_true, and_self, and_true, true_and]

theorem requirementsChannelsLawful_ft (fl : Flags) (hv : fl.vcCopy = false) (htc : fl.tokenCons = true)
    [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (offset : ℕ) :
    ((main fl hsize hS hK hA input).operations offset).RequirementsChannelsLawful
      (elaborated fl hsize hS hK hA).channelsWithGuarantees [] := by
  cwr_facts
  have hKL : PP.KeystoreLeaf.circuit.channelsWithRequirements = [] := rfl
  have hIZ : (Circomlib.IsZero.circuit (p := BN254_PRIME)).channelsWithRequirements = [] := rfl
  have hVCc : (VC.circuit fl hsize).channelsWithRequirements = [] := rfl
  have hVCo : (PP.ValueConservation.circuit hsize).channelsWithRequirements = [] := rfl
  simp only [circuit_norm, seval, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · simp only [inputNote_scr, outputNote_scr, hN6, hN128, hN160, hLq, hB, h2, h3, h4, hP2, hP3, hNC, hKL, hIZ,
      hVCc, hVCo]
    simp
  · intro ch hch
    simp only [inputNote_sc, outputNote_sc] at hch
    simp at hch
  · intro env _
    simp only [inputNote_ireq, outputNote_ireq, implies_true, and_self, and_true, true_and]

theorem requirementsChannelsLawful_tf (fl : Flags) (hv : fl.vcCopy = true) (htc : fl.tokenCons = false)
    [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (offset : ℕ) :
    ((main fl hsize hS hK hA input).operations offset).RequirementsChannelsLawful
      (elaborated fl hsize hS hK hA).channelsWithGuarantees [] := by
  cwr_facts
  have hKL : PP.KeystoreLeaf.circuit.channelsWithRequirements = [] := rfl
  have hIZ : (Circomlib.IsZero.circuit (p := BN254_PRIME)).channelsWithRequirements = [] := rfl
  have hVCc : (VC.circuit fl hsize).channelsWithRequirements = [] := rfl
  have hVCo : (PP.ValueConservation.circuit hsize).channelsWithRequirements = [] := rfl
  simp only [circuit_norm, seval, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · simp only [inputNote_scr, outputNote_scr, hN6, hN128, hN160, hLq, hB, h2, h3, h4, hP2, hP3, hNC, hKL, hIZ,
      hVCc, hVCo]
    simp
  · intro ch hch
    simp only [inputNote_sc, outputNote_sc] at hch
    simp at hch
  · intro env _
    simp only [inputNote_ireq, outputNote_ireq, implies_true, and_self, and_true, true_and]

theorem requirementsChannelsLawful_tt (fl : Flags) (hv : fl.vcCopy = true) (htc : fl.tokenCons = true)
    [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (offset : ℕ) :
    ((main fl hsize hS hK hA input).operations offset).RequirementsChannelsLawful
      (elaborated fl hsize hS hK hA).channelsWithGuarantees [] := by
  cwr_facts
  have hKL : PP.KeystoreLeaf.circuit.channelsWithRequirements = [] := rfl
  have hIZ : (Circomlib.IsZero.circuit (p := BN254_PRIME)).channelsWithRequirements = [] := rfl
  have hVCc : (VC.circuit fl hsize).channelsWithRequirements = [] := rfl
  have hVCo : (PP.ValueConservation.circuit hsize).channelsWithRequirements = [] := rfl
  simp only [circuit_norm, seval, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · simp only [inputNote_scr, outputNote_scr, hN6, hN128, hN160, hLq, hB, h2, h3, h4, hP2, hP3, hNC, hKL, hIZ,
      hVCc, hVCo]
    simp
  · intro ch hch
    simp only [inputNote_sc, outputNote_sc] at hch
    simp at hch
  · intro env _
    simp only [inputNote_ireq, outputNote_ireq, implies_true, and_self, and_true, true_and]

theorem requirementsChannelsLawful (fl : Flags) [NeZero nInputs] [NeZero mOutputs]
    (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (offset : ℕ) :
    ((main fl hsize hS hK hA input).operations offset).RequirementsChannelsLawful
      (elaborated fl hsize hS hK hA).channelsWithGuarantees [] := by
  cases hv : fl.vcCopy <;> cases htc : fl.tokenCons <;>
  first
    | exact requirementsChannelsLawful_ff fl hv htc hsize hS hK hA input offset
    | exact requirementsChannelsLawful_ft fl hv htc hsize hS hK hA input offset
    | exact requirementsChannelsLawful_tf fl hv htc hsize hS hK hA input offset
    | exact requirementsChannelsLawful_tt fl hv htc hsize hS hK hA input offset

theorem inputNote_cw0_fff (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = false)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false })
        FormalAssertion.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
         hI] at hAg ⊢
       try simp (disch := omega) only [hAg.get_eq])
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
       )

theorem inputNote_output_eq_fff (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = false)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  have hL : Operations.localLength (inputNote fl hS hA input i off).2 =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := inputNote_localLength fl hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem inputNote_cw0_fft (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = false)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false })
        FormalAssertion.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
         hI] at hAg ⊢
       try simp (disch := omega) only [hAg.get_eq])
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
       )

theorem inputNote_output_eq_fft (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = false)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  have hL : Operations.localLength (inputNote fl hS hA input i off).2 =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := inputNote_localLength fl hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem inputNote_cw0_ftf (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = true)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false })
        FormalAssertion.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
         hI] at hAg ⊢
       try simp (disch := omega) only [hAg.get_eq])
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
       )

theorem inputNote_output_eq_ftf (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = true)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  have hL : Operations.localLength (inputNote fl hS hA input i off).2 =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := inputNote_localLength fl hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem inputNote_cw0_ftt (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = true)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false })
        FormalAssertion.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
         hI] at hAg ⊢
       try simp (disch := omega) only [hAg.get_eq])
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
       )

theorem inputNote_output_eq_ftt (fl : Flags) (h6 : fl.depth6 = false) (hr : fl.range128 = true)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  have hL : Operations.localLength (inputNote fl hS hA input i off).2 =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := inputNote_localLength fl hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem inputNote_cw0_tff (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = false)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false })
        FormalAssertion.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
         hI] at hAg ⊢
       try simp (disch := omega) only [hAg.get_eq])
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
       )

theorem inputNote_output_eq_tff (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = false)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  have hL : Operations.localLength (inputNote fl hS hA input i off).2 =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := inputNote_localLength fl hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem inputNote_cw0_tft (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = false)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false })
        FormalAssertion.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
         hI] at hAg ⊢
       try simp (disch := omega) only [hAg.get_eq])
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
       )

theorem inputNote_output_eq_tft (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = false)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  have hL : Operations.localLength (inputNote fl hS hA input i off).2 =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := inputNote_localLength fl hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem inputNote_cw0_ttf (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = true)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false })
        FormalAssertion.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
         hI] at hAg ⊢
       try simp (disch := omega) only [hAg.get_eq])
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
       )

theorem inputNote_output_eq_ttf (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = true)
    (hl : fl.leafTag = false) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  have hL : Operations.localLength (inputNote fl hS hA input i off).2 =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := inputNote_localLength fl hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem inputNote_cw0_ttt (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = true)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false })
        FormalAssertion.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
         hI] at hAg ⊢
       try simp (disch := omega) only [hAg.get_eq])
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
         Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
         Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
       )

theorem inputNote_output_eq_ttt (fl : Flags) (h6 : fl.depth6 = true) (hr : fl.range128 = true)
    (hl : fl.leafTag = true) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  have hL : Operations.localLength (inputNote fl hS hA input i off).2 =
      inputNoteLen fl stateMaxDepth associationSetMaxDepth := inputNote_localLength fl hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, inputNote, gate, h6, hr, hl, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem inputNote_cw0 (fl : Flags) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (inputNote fl hS hA input i off).2 := by
  cases h6 : fl.depth6 <;> cases hr : fl.range128 <;> cases hl : fl.leafTag <;>
  first
    | exact inputNote_cw0_fff fl h6 hr hl hS hA input i off env env' hI
    | exact inputNote_cw0_fft fl h6 hr hl hS hA input i off env env' hI
    | exact inputNote_cw0_ftf fl h6 hr hl hS hA input i off env env' hI
    | exact inputNote_cw0_ftt fl h6 hr hl hS hA input i off env env' hI
    | exact inputNote_cw0_tff fl h6 hr hl hS hA input i off env env' hI
    | exact inputNote_cw0_tft fl h6 hr hl hS hA input i off env env' hI
    | exact inputNote_cw0_ttf fl h6 hr hl hS hA input i off env env' hI
    | exact inputNote_cw0_ttt fl h6 hr hl hS hA input i off env env' hI

theorem inputNote_output_eq (fl : Flags) (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + inputNoteLen fl stateMaxDepth associationSetMaxDepth) env') :
    Expression.eval env.toEnvironment (inputNote fl hS hA input i off).1 =
      Expression.eval env'.toEnvironment (inputNote fl hS hA input i off).1 := by
  cases h6 : fl.depth6 <;> cases hr : fl.range128 <;> cases hl : fl.leafTag <;>
  first
    | exact inputNote_output_eq_fff fl h6 hr hl hS hA input i off env env' hAg
    | exact inputNote_output_eq_fft fl h6 hr hl hS hA input i off env env' hAg
    | exact inputNote_output_eq_ftf fl h6 hr hl hS hA input i off env env' hAg
    | exact inputNote_output_eq_ftt fl h6 hr hl hS hA input i off env env' hAg
    | exact inputNote_output_eq_tff fl h6 hr hl hS hA input i off env env' hAg
    | exact inputNote_output_eq_tft fl h6 hr hl hS hA input i off env env' hAg
    | exact inputNote_output_eq_ttf fl h6 hr hl hS hA input i off env env' hAg
    | exact inputNote_output_eq_ttt fl h6 hr hl hS hA input i off env env' hAg

theorem outputNote_cw0 (fl : Flags)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (outputNote fl input j off).2 := by
  simp only [circuit_norm] at hI
  cases hr : fl.range128 <;>
  simp only [CWc, circuit_norm, outputNote, gate, hr, ↓reduceIte, Bool.false_eq_true]
  all_goals and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, hI] at hAg ⊢)
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit])

theorem outputNote_output_eq (fl : Flags)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (off : ℕ) (env env' : ProverEnvironment F)
    (hAg : env.AgreesBelow (off + outputNoteLen fl) env') :
    Expression.eval env.toEnvironment (outputNote fl input j off).1 =
      Expression.eval env'.toEnvironment (outputNote fl input j off).1 := by
  have hL : Operations.localLength (outputNote fl input j off).2 = outputNoteLen fl :=
    outputNote_localLength fl input j off
  rw [← hL] at hAg
  cases hr : fl.range128 <;>
  simp +instances only [circuit_norm, outputNote, gate, hr, ↓reduceIte, Bool.false_eq_true,
    Circomlib.Num2Bits.circuit, PP.NoteCommitment.circuit, Circomlib.Poseidon.circuit] at hAg ⊢ <;>
  simp (disch := omega) only [hAg.get_eq]

theorem computableWitnesses_ff (fl : Flags) (hv : fl.vcCopy = false) (htc : fl.tokenCons = false)
    [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) :
    FormalCircuitBase.ComputableWitnesses (F := F)
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA) := by
  intro off input env env'
  refine ⟨forAll_guard fun hI => ?_, fun hI => ?_⟩
  · simp only [CircuitType.eval_var_prover_to_verifier] at hI
    have hI' := hI
    simp only [circuit_norm] at hI
    simp only [CWc, circuit_norm, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true]
    and_intros
    all_goals first
      | exact fun i => inputNote_cw0 fl hS hA input i _ env env' hI'
      | exact fun j => outputNote_cw0 fl input j _ env env' hI'
      | apply (config := { synthAssignedInstances := false })
          GeneralFormalCircuit.toSubcircuit_computableWitnesses
      | apply (config := { synthAssignedInstances := false })
          FormalCircuit.toSubcircuit_computableWitnesses
      | apply (config := { synthAssignedInstances := false })
          FormalAssertion.toSubcircuit_computableWitnesses
      | skip
    all_goals first
      | (intro hAg
         simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
           Circomlib.IsZero.circuit, hI] at hAg ⊢
         try simp (disch := omega) only [hAg.get_eq])
      | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
           Circomlib.IsZero.circuit])
  · intro hAg
    simp only [CircuitType.eval_var_prover_to_verifier] at hI
    simp only [circuit_norm] at hI
    simp only [circuit_norm, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true,
      PP.Transact.Outputs.mk.injEq] at hAg ⊢
    have hLi : ∀ (i : Fin nInputs) o, Operations.localLength (inputNote fl hS hA input i o).2 =
        inputNoteLen fl stateMaxDepth associationSetMaxDepth :=
      fun i o => inputNote_localLength fl hS hA input i o
    have hLo : ∀ (j : Fin mOutputs) o, Operations.localLength (outputNote fl input j o).2 =
        outputNoteLen fl := fun j o => outputNote_localLength fl input j o
    simp only [hLi, hLo] at hAg ⊢
    refine ⟨Vector.ext fun i hi => ?_, Vector.ext fun j hj => ?_⟩
    · simp only [Vector.getElem_mapFinRange]
      have h1 : i * inputNoteLen fl stateMaxDepth associationSetMaxDepth +
          inputNoteLen fl stateMaxDepth associationSetMaxDepth ≤
          nInputs * inputNoteLen fl stateMaxDepth associationSetMaxDepth := by
        have := Nat.mul_le_mul_right (inputNoteLen fl stateMaxDepth associationSetMaxDepth)
          (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        exact this
      exact inputNote_output_eq fl hS hA input ⟨i, hi⟩ _ env env' (hAg.of_le (by omega))
    · simp only [Vector.getElem_mapFinRange]
      have h1 : j * outputNoteLen fl + outputNoteLen fl ≤ mOutputs * outputNoteLen fl := by
        have := Nat.mul_le_mul_right (outputNoteLen fl) (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this
        exact this
      exact outputNote_output_eq fl input ⟨j, hj⟩ _ env env' (hAg.of_le (by omega))

theorem computableWitnesses_ft (fl : Flags) (hv : fl.vcCopy = false) (htc : fl.tokenCons = true)
    [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) :
    FormalCircuitBase.ComputableWitnesses (F := F)
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA) := by
  intro off input env env'
  refine ⟨forAll_guard fun hI => ?_, fun hI => ?_⟩
  · simp only [CircuitType.eval_var_prover_to_verifier] at hI
    have hI' := hI
    simp only [circuit_norm] at hI
    simp only [CWc, circuit_norm, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true]
    and_intros
    all_goals first
      | exact fun i => inputNote_cw0 fl hS hA input i _ env env' hI'
      | exact fun j => outputNote_cw0 fl input j _ env env' hI'
      | apply (config := { synthAssignedInstances := false })
          GeneralFormalCircuit.toSubcircuit_computableWitnesses
      | apply (config := { synthAssignedInstances := false })
          FormalCircuit.toSubcircuit_computableWitnesses
      | apply (config := { synthAssignedInstances := false })
          FormalAssertion.toSubcircuit_computableWitnesses
      | skip
    all_goals first
      | (intro hAg
         simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
           Circomlib.IsZero.circuit, hI] at hAg ⊢
         try simp (disch := omega) only [hAg.get_eq])
      | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
           Circomlib.IsZero.circuit])
  · intro hAg
    simp only [CircuitType.eval_var_prover_to_verifier] at hI
    simp only [circuit_norm] at hI
    simp only [circuit_norm, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true,
      PP.Transact.Outputs.mk.injEq] at hAg ⊢
    have hLi : ∀ (i : Fin nInputs) o, Operations.localLength (inputNote fl hS hA input i o).2 =
        inputNoteLen fl stateMaxDepth associationSetMaxDepth :=
      fun i o => inputNote_localLength fl hS hA input i o
    have hLo : ∀ (j : Fin mOutputs) o, Operations.localLength (outputNote fl input j o).2 =
        outputNoteLen fl := fun j o => outputNote_localLength fl input j o
    simp only [hLi, hLo] at hAg ⊢
    refine ⟨Vector.ext fun i hi => ?_, Vector.ext fun j hj => ?_⟩
    · simp only [Vector.getElem_mapFinRange]
      have h1 : i * inputNoteLen fl stateMaxDepth associationSetMaxDepth +
          inputNoteLen fl stateMaxDepth associationSetMaxDepth ≤
          nInputs * inputNoteLen fl stateMaxDepth associationSetMaxDepth := by
        have := Nat.mul_le_mul_right (inputNoteLen fl stateMaxDepth associationSetMaxDepth)
          (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        exact this
      exact inputNote_output_eq fl hS hA input ⟨i, hi⟩ _ env env' (hAg.of_le (by omega))
    · simp only [Vector.getElem_mapFinRange]
      have h1 : j * outputNoteLen fl + outputNoteLen fl ≤ mOutputs * outputNoteLen fl := by
        have := Nat.mul_le_mul_right (outputNoteLen fl) (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this
        exact this
      exact outputNote_output_eq fl input ⟨j, hj⟩ _ env env' (hAg.of_le (by omega))

theorem computableWitnesses_tf (fl : Flags) (hv : fl.vcCopy = true) (htc : fl.tokenCons = false)
    [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) :
    FormalCircuitBase.ComputableWitnesses (F := F)
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA) := by
  intro off input env env'
  refine ⟨forAll_guard fun hI => ?_, fun hI => ?_⟩
  · simp only [CircuitType.eval_var_prover_to_verifier] at hI
    have hI' := hI
    simp only [circuit_norm] at hI
    simp only [CWc, circuit_norm, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true]
    and_intros
    all_goals first
      | exact fun i => inputNote_cw0 fl hS hA input i _ env env' hI'
      | exact fun j => outputNote_cw0 fl input j _ env env' hI'
      | apply (config := { synthAssignedInstances := false })
          GeneralFormalCircuit.toSubcircuit_computableWitnesses
      | apply (config := { synthAssignedInstances := false })
          FormalCircuit.toSubcircuit_computableWitnesses
      | apply (config := { synthAssignedInstances := false })
          FormalAssertion.toSubcircuit_computableWitnesses
      | skip
    all_goals first
      | (intro hAg
         simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
           Circomlib.IsZero.circuit, hI] at hAg ⊢
         try simp (disch := omega) only [hAg.get_eq])
      | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
           Circomlib.IsZero.circuit])
  · intro hAg
    simp only [CircuitType.eval_var_prover_to_verifier] at hI
    simp only [circuit_norm] at hI
    simp only [circuit_norm, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true,
      PP.Transact.Outputs.mk.injEq] at hAg ⊢
    have hLi : ∀ (i : Fin nInputs) o, Operations.localLength (inputNote fl hS hA input i o).2 =
        inputNoteLen fl stateMaxDepth associationSetMaxDepth :=
      fun i o => inputNote_localLength fl hS hA input i o
    have hLo : ∀ (j : Fin mOutputs) o, Operations.localLength (outputNote fl input j o).2 =
        outputNoteLen fl := fun j o => outputNote_localLength fl input j o
    simp only [hLi, hLo] at hAg ⊢
    refine ⟨Vector.ext fun i hi => ?_, Vector.ext fun j hj => ?_⟩
    · simp only [Vector.getElem_mapFinRange]
      have h1 : i * inputNoteLen fl stateMaxDepth associationSetMaxDepth +
          inputNoteLen fl stateMaxDepth associationSetMaxDepth ≤
          nInputs * inputNoteLen fl stateMaxDepth associationSetMaxDepth := by
        have := Nat.mul_le_mul_right (inputNoteLen fl stateMaxDepth associationSetMaxDepth)
          (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        exact this
      exact inputNote_output_eq fl hS hA input ⟨i, hi⟩ _ env env' (hAg.of_le (by omega))
    · simp only [Vector.getElem_mapFinRange]
      have h1 : j * outputNoteLen fl + outputNoteLen fl ≤ mOutputs * outputNoteLen fl := by
        have := Nat.mul_le_mul_right (outputNoteLen fl) (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this
        exact this
      exact outputNote_output_eq fl input ⟨j, hj⟩ _ env env' (hAg.of_le (by omega))

theorem computableWitnesses_tt (fl : Flags) (hv : fl.vcCopy = true) (htc : fl.tokenCons = true)
    [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) :
    FormalCircuitBase.ComputableWitnesses (F := F)
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA) := by
  intro off input env env'
  refine ⟨forAll_guard fun hI => ?_, fun hI => ?_⟩
  · simp only [CircuitType.eval_var_prover_to_verifier] at hI
    have hI' := hI
    simp only [circuit_norm] at hI
    simp only [CWc, circuit_norm, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true]
    and_intros
    all_goals first
      | exact fun i => inputNote_cw0 fl hS hA input i _ env env' hI'
      | exact fun j => outputNote_cw0 fl input j _ env env' hI'
      | apply (config := { synthAssignedInstances := false })
          GeneralFormalCircuit.toSubcircuit_computableWitnesses
      | apply (config := { synthAssignedInstances := false })
          FormalCircuit.toSubcircuit_computableWitnesses
      | apply (config := { synthAssignedInstances := false })
          FormalAssertion.toSubcircuit_computableWitnesses
      | skip
    all_goals first
      | (intro hAg
         simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
           Circomlib.IsZero.circuit, hI] at hAg ⊢
         try simp (disch := omega) only [hAg.get_eq])
      | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
           Circomlib.IsZero.circuit])
  · intro hAg
    simp only [CircuitType.eval_var_prover_to_verifier] at hI
    simp only [circuit_norm] at hI
    simp only [circuit_norm, main, gate, hv, htc, ↓reduceIte, Bool.false_eq_true,
      PP.Transact.Outputs.mk.injEq] at hAg ⊢
    have hLi : ∀ (i : Fin nInputs) o, Operations.localLength (inputNote fl hS hA input i o).2 =
        inputNoteLen fl stateMaxDepth associationSetMaxDepth :=
      fun i o => inputNote_localLength fl hS hA input i o
    have hLo : ∀ (j : Fin mOutputs) o, Operations.localLength (outputNote fl input j o).2 =
        outputNoteLen fl := fun j o => outputNote_localLength fl input j o
    simp only [hLi, hLo] at hAg ⊢
    refine ⟨Vector.ext fun i hi => ?_, Vector.ext fun j hj => ?_⟩
    · simp only [Vector.getElem_mapFinRange]
      have h1 : i * inputNoteLen fl stateMaxDepth associationSetMaxDepth +
          inputNoteLen fl stateMaxDepth associationSetMaxDepth ≤
          nInputs * inputNoteLen fl stateMaxDepth associationSetMaxDepth := by
        have := Nat.mul_le_mul_right (inputNoteLen fl stateMaxDepth associationSetMaxDepth)
          (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        exact this
      exact inputNote_output_eq fl hS hA input ⟨i, hi⟩ _ env env' (hAg.of_le (by omega))
    · simp only [Vector.getElem_mapFinRange]
      have h1 : j * outputNoteLen fl + outputNoteLen fl ≤ mOutputs * outputNoteLen fl := by
        have := Nat.mul_le_mul_right (outputNoteLen fl) (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this
        exact this
      exact outputNote_output_eq fl input ⟨j, hj⟩ _ env env' (hAg.of_le (by omega))

theorem computableWitnesses (fl : Flags) [NeZero nInputs] [NeZero mOutputs]
    (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) :
    FormalCircuitBase.ComputableWitnesses (F := F)
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main fl hsize hS hK hA) := by
  cases hv : fl.vcCopy <;> cases htc : fl.tokenCons <;>
  first
    | exact computableWitnesses_ff fl hv htc hsize hS hK hA
    | exact computableWitnesses_ft fl hv htc hsize hS hK hA
    | exact computableWitnesses_tf fl hv htc hsize hS hK hA
    | exact computableWitnesses_tt fl hv htc hsize hS hK hA

/-! ## The flat constraints -/

open PP.Main.Transact (two_pow_22_lt two_pow_18_lt stateDepth keystoreDepth aspDepth) in
/-- The flagged main at the deployed depths, with its two bundle obligations (no `Spec`). -/
def base (fl : Flags) {n m : ℕ} [NeZero n] [NeZero m] (hsize : n + m < 2^64) :
    FormalCircuitBase F (PP.Main.Transact.Inputs n m) (PP.Transact.Outputs n m) where
  main := PP.Mutants.Transact.main fl hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt
  elaborated := elaborated fl hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt
  requirementsChannelsLawful := requirementsChannelsLawful fl hsize _ _ _
  computableWitnesses := computableWitnesses fl hsize _ _ _

open PP.Main.Transact (two_pow_22_lt two_pow_18_lt stateDepth keystoreDepth aspDepth) in
/-- Every input meeting `InputFacts fl` has an environment that holds it and satisfies the flat
constraints of `ops fl`. The argument of `GeneralFormalCircuit.exists_constraintsHold`. -/
theorem flat_complete (fl : Flags) {n m : ℕ} [NeZero n] [NeZero m] (hsize : n + m < 2^64)
    (x : PP.Main.Transact.Inputs n m F) (hx : InputFacts fl x) :
    ∃ env : Environment F,
      (ops fl n m hsize).ConstraintsHold env ∧ eval env (PP.Main.Transact.inputVars n m) = x := by
  have hSd : stateDepth < 2^6 := by norm_num [stateDepth]
  have hKd : keystoreDepth < 2^6 := by norm_num [keystoreDepth]
  have hAd : aspDepth < 2^6 := by norm_num [aspDepth]
  let env := (base fl hsize).proverEnvironment x (.empty F) default
  have h_in : eval env (varFromOffset (PP.Main.Transact.Inputs n m) 0 :
      Var (PP.Main.Transact.Inputs n m) F) = x :=
    (base fl hsize).eval_proverEnvironment ..
  have h_uses := (base fl hsize).proverEnvironment_usesLocalWitnesses x (.empty F) default
  have h_cons := (base fl hsize).subcircuitsConsistent
    (varFromOffset (PP.Main.Transact.Inputs n m) 0) (size (PP.Main.Transact.Inputs n m))
  have h_c := Circuit.can_replace_completeness_and_guarantees h_cons h_uses
    (completeness fl hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt hSd hKd hAd _ env _
      (env.can_replace_usesLocalWitnessesCompleteness h_cons h_uses) x h_in hx).1
  refine ⟨env.toEnvironment, ?_, ?_⟩
  · unfold ops PP.Main.Transact.inputVars
    rw [← PP.Top.TransactComplete.size_inputs]
    exact h_c.1
  · rw [ProvableType.eval_varFromOffset_prover] at h_in
    rw [PP.Main.Transact.inputVars, ProvableType.eval_varFromOffset]
    exact h_in

end PP.Mutants.Transact
