import PP.Circuit.Transact

/-! # Transact: completeness of the copy against `PP.Transact.Spec` -/

namespace PP.Transact

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

variable {nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth : ℕ}

/-- The condition `circuit_proof_start` puts on the operations in a completeness goal. -/
abbrev CC (env : ProverEnvironment F) : ConditionNoOffset F :=
  { assert := fun e => Expression.eval env.toEnvironment e = 0,
    lookup := fun l => l.Completeness env.toEnvironment,
    interact := fun i => i.Guarantees env.toEnvironment,
    subcircuit := fun {_m} s => s.ProverAssumptions env }

/-- Reads a Poseidon input vector as a literal through its list, without unifying vectors. -/
theorem poseidon3_eq {a b : F} {v : Vector F 2} (hv : v.toList = [a, b]) :
    poseidon params_t3 v = poseidon params_t3 #v[a, b] :=
  congrArg _ (Vector.toList_inj.mp hv)

theorem poseidon4_eq {a b c : F} {v : Vector F 3} (hv : v.toList = [a, b, c]) :
    poseidon params_t4 v = poseidon params_t4 #v[a, b, c] :=
  congrArg _ (Vector.toList_inj.mp hv)

theorem inputNote_complete (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts iv)
    (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputNote hS hA input i off).2) :
    Operations.forAllNoOffset (CC env) (inputNote hS hA input i off).2 := by
  obtain ⟨hSd', hAd', hV, hSI, hSR, hAI, hAR⟩ := hI.2.2.2.2.2.1 i
  simp +instances only [CC, inputNote, circuit_norm, Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit,
    Circomlib.Poseidon.Spec, PP.NoteCommitment.Spec, PP.BinaryMerkleRoot.Spec,
    PP.BinaryMerkleRoot.ProverAssumptions] at h hE ⊢
  simp only [hE] at h ⊢
  simp only [Fin.getElem_fin] at hSd' hAd' hV hSI hSR hAI hAR
  obtain ⟨-, hLe1, -, hLe2, -, hNA, hC, hTL, hB1, hLH, hB2, -⟩ := h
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
  refine ⟨hD6s, ⟨hD6s, by rw [hsv]; exact hSd⟩, hle1, hD6a, ⟨hD6a, by rw [hav]; exact hAd⟩, hle2,
    hV, hSI, ?_, hAI, ?_⟩
  · have hNA' := hNA.trans (poseidon3_eq rfl)
    have hC' := hC.trans (poseidon3_eq rfl)
    have hTL' := hTL.trans (poseidon4_eq rfl)
    have hC'' := hC'.trans (congrArg (fun z => poseidon params_t3
      #v[PP.NoteCommitment.precommitmentOf z _ _ _, _]) (Eq.trans (congrArg env.get (by omega)) hNA'))
    have hL := hTL'.trans (congrArg (fun z => poseidon params_t4 #v[_, z, _])
      (Eq.trans (congrArg env.get (by omega)) hC''))
    refine Eq.trans (congrArg env.get (by omega)) (hR1.trans (Eq.trans ?_ hSR.symm))
    exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z _ _ _)
      (Eq.trans (congrArg env.get (by omega)) hL)
  · have e1 := hR2.trans (congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z _ _ _)
      (Eq.trans (congrArg env.get (by omega)) hLH))
    have e2 := e1.trans hAR.symm
    exact Eq.trans (congrArg env.get (by omega)) e2

theorem outputNote_complete (env : ProverEnvironment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env.toEnvironment input = iv) (hI : InputFacts iv)
    (j : Fin mOutputs) (off : ℕ) :
    Operations.forAllNoOffset (CC env) (outputNote input j off).2 := by
  have hV := hI.2.2.2.2.2.2.1 j
  simp +instances only [CC, outputNote, circuit_norm, Circomlib.Num2Bits.circuit,
    PP.NoteCommitment.circuit] at hE ⊢
  simp only [hE]
  simp only [Fin.getElem_fin] at hV
  exact hV

/-- Completeness of the Transact copy: inputs meeting `ProverAssumptions` have a witness. -/
theorem completeness [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hKd : keystoreMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6) :
    GeneralFormalCircuit.Completeness F
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main hsize hS hK hA)
      (fun input _ _ => ProverAssumptions input) (fun _ _ _ => True) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, Circomlib.IsZero.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26⟩ := h_input
  have hE : eval env.toEnvironment
      (⟨input_var_stateRoot, input_var_keystoreRoot, input_var_associationSetRoot, input_var_amountOut, input_var_tokenIdOut, input_var_context, input_var_ownerAddress, input_var_privateNullifyingKey, input_var_privateRevocableKey, input_var_keystoreLeafIndex, input_var_keystoreSiblings, input_var_keystoreTreeDepth, input_var_noteSecret, input_var_value, input_var_label, input_var_tokenId, input_var_stateLeafIndex, input_var_stateSiblings, input_var_stateTreeDepth, input_var_associationSetLeafIndex, input_var_associationSetSiblings, input_var_associationSetTreeDepth, input_var_timestamp, input_var_outputNoteAddressHash, input_var_outputValue, input_var_outputLabel⟩ :
        Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F) =
      ⟨input_stateRoot, input_keystoreRoot, input_associationSetRoot, input_amountOut, input_tokenIdOut, input_context, input_ownerAddress, input_privateNullifyingKey, input_privateRevocableKey, input_keystoreLeafIndex, input_keystoreSiblings, input_keystoreTreeDepth, input_noteSecret, input_value, input_label, input_tokenId, input_stateLeafIndex, input_stateSiblings, input_stateTreeDepth, input_associationSetLeafIndex, input_associationSetSiblings, input_associationSetTreeDepth, input_timestamp, input_outputNoteAddressHash, input_outputValue, input_outputLabel⟩ := by
    simp only [circuit_norm, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26]
  have hI := h_assumptions
  obtain ⟨hTok, hTokO, hKD, hKI, hKR, -, -, hVC, hTC⟩ := h_assumptions
  obtain ⟨-, -, hAuth, hLeaf, hBMR, -, hLe, hIn, -, -, hIsZ, hCtx⟩ := h_env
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
  simp only [keystoreLeafOf] at hKR
  refine ⟨hTok, hTokO, hKI, ?_, hD6, ⟨hD6, by rw [hmv]; exact hKd⟩, hle,
    fun i => inputNote_complete hS hA hSd hAd env _ _ hE hI i _ (hIn i),
    fun j => outputNote_complete env _ _ hE hI j _, hVC, ?_, hCtx⟩
  · refine Eq.trans (congrArg env.get (by omega)) (hRoot.trans (Eq.trans ?_ hKR.symm))
    exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z input_keystoreSiblings
      (Utils.Bits.fieldToBits keystoreMaxDepth input_keystoreLeafIndex)
      (ZMod.val input_keystoreTreeDepth)) (Eq.trans (congrArg env.get (by omega)) hL)
  · rcases eq_or_ne input_amountOut 0 with h0 | h0
    · rw [Eq.trans (congrArg env.get (by omega)) hIsZ, ite_eq_left_of_eq_true _ _ (eq_true h0), sub_self,
        mul_zero]
    · rw [show input_tokenId = input_tokenIdOut from hTC h0, sub_self, zero_mul]

end PP.Transact
