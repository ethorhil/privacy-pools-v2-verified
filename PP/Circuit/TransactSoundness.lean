import PP.Circuit.Transact

/-! # Transact: soundness of the copy against `PP.Transact.Spec` -/

namespace PP.Transact

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 poseidon)

variable {nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth : ℕ}

namespace Sound

/-! Helpers. Each loop iteration is handled on its own (`inputNote_sound`, `outputNote_sound`);
Poseidon equations are chained with `subst` inside small lemmas (`*_chain`) rather than `rw`,
and the cell-index equations between layout terms are closed by `idx_tac`. -/

set_option maxRecDepth 8000 in
theorem noteCommitment_output (x : Var PP.NoteCommitment.Inputs F) (n : ℕ) :
    PP.NoteCommitment.circuit.output x n = var ⟨n + 1196⟩ := rfl

theorem depth_le {d : F} {M : ℕ} {o : F} (hd : d.val < 2^6) (hM : M < 2^6)
    (hLe : d.val < 2^6 ∧ ZMod.val (M : F) < 2^6 → o = if d.val ≤ ZMod.val (M : F) then 1 else 0)
    (hOne : o = 1) : d.val ≤ M := by
  have hmv : ZMod.val (M : F) = M := ZMod.val_natCast_of_lt (by have := two_pow_6_lt; omega)
  rw [hmv] at hLe
  have hle := hLe ⟨hd, hM⟩
  by_contra hc
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hle
  exact one_ne_zero (hOne.symm.trans hle)

theorem input_chain
    (x : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (i : Fin nInputs) {a c q r l r2 n : F}
    (hds : x.stateTreeDepth[i].val ≤ stateMaxDepth)
    (hda : x.associationSetTreeDepth[i].val ≤ associationSetMaxDepth)
    (hNA : a = poseidon params_t3 #v[x.ownerAddress, x.noteSecret[i]])
    (hC : c = poseidon params_t3
      #v[PP.NoteCommitment.precommitmentOf a x.tokenId x.value[i] 0, x.label[i]])
    (hTL : q = poseidon params_t4 #v[COMMITMENT_LEAF_TAG, c, x.timestamp[i]])
    (hRootS : r = if x.stateTreeDepth[i].val ≤ stateMaxDepth then
      PP.BinaryMerkleRoot.nodeAt q x.stateSiblings[i]
        (Utils.Bits.fieldToBits stateMaxDepth x.stateLeafIndex[i]) x.stateTreeDepth[i].val else 0)
    (hEqS : r = x.stateRoot)
    (hLH : l = poseidon params_t2 #v[x.label[i]])
    (hRootA : r2 = if x.associationSetTreeDepth[i].val ≤ associationSetMaxDepth then
      PP.BinaryMerkleRoot.nodeAt l x.associationSetSiblings[i]
        (Utils.Bits.fieldToBits associationSetMaxDepth x.associationSetLeafIndex[i])
        x.associationSetTreeDepth[i].val else 0)
    (hEqA : r2 = x.associationSetRoot)
    (hNull : n = poseidon params_t3 #v[x.privateNullifyingKey, c]) :
    (x.stateRoot = PP.BinaryMerkleRoot.nodeAt (stateLeafOf x i) x.stateSiblings[i]
        (Utils.Bits.fieldToBits stateMaxDepth x.stateLeafIndex[i]) x.stateTreeDepth[i].val ∧
      x.associationSetRoot = PP.BinaryMerkleRoot.nodeAt (poseidon params_t2 #v[x.label[i]])
        x.associationSetSiblings[i]
        (Utils.Bits.fieldToBits associationSetMaxDepth x.associationSetLeafIndex[i])
        x.associationSetTreeDepth[i].val) ∧
    n = poseidon params_t3 #v[x.privateNullifyingKey, inputCommitmentOf x i] := by
  subst hNA hC hTL hLH hEqS hEqA hNull
  rw [ite_eq_left_of_eq_true _ _ (eq_true hds)] at hRootS
  rw [ite_eq_left_of_eq_true _ _ (eq_true hda)] at hRootA
  exact ⟨⟨hRootS, hRootA⟩, rfl⟩

theorem inputNote_sound (hS : 2^stateMaxDepth < BN254_PRIME) (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (env : Environment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env input = iv) (i : Fin nInputs) (k : ℕ)
    (h : Operations.forAllNoOffset (PP.ValueConservation.SC env) (inputNote hS hA input i k).2) :
    ((iv.stateTreeDepth[i].val ≤ stateMaxDepth ∧
      iv.associationSetTreeDepth[i].val ≤ associationSetMaxDepth ∧
      iv.value[i].val < 2^128 ∧
      iv.stateLeafIndex[i].val < 2^stateMaxDepth ∧
      iv.stateRoot = PP.BinaryMerkleRoot.nodeAt (stateLeafOf iv i) iv.stateSiblings[i]
        (Utils.Bits.fieldToBits stateMaxDepth iv.stateLeafIndex[i]) iv.stateTreeDepth[i].val ∧
      iv.associationSetLeafIndex[i].val < 2^associationSetMaxDepth ∧
      iv.associationSetRoot = PP.BinaryMerkleRoot.nodeAt (poseidon params_t2 #v[iv.label[i]])
        iv.associationSetSiblings[i]
        (Utils.Bits.fieldToBits associationSetMaxDepth iv.associationSetLeafIndex[i])
        iv.associationSetTreeDepth[i].val) ∧
     Expression.eval env (inputNote hS hA input i k).1 =
      poseidon params_t3 #v[iv.privateNullifyingKey, inputCommitmentOf iv i]) ∧
    Operations.forAllNoOffset (PP.ValueConservation.RC env) (inputNote hS hA input i k).2 := by
  have hE2 : ProvableStruct.eval env input = iv := by
    simp only [circuit_norm] at hE; exact hE
  simp only [PP.ValueConservation.SC, PP.ValueConservation.RC, inputNote, circuit_norm,
    Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.BinaryMerkleRoot.circuit, noteCommitment_output,
    noteCommitment_localLength, hE2] at h ⊢
  obtain ⟨⟨hD6s, -⟩, hLeS, hOneS, ⟨hD6a, -⟩, hLeA, hOneA, ⟨hVal, -⟩, hNA, hNC, hTL, hBS, hEqS,
    hLH, hBA, hEqA, hNull⟩ := h
  have hds := depth_le hD6s hSd hLeS hOneS
  have hda := depth_le hD6a hAd hLeA hOneA
  obtain ⟨hIdxS, hRootS⟩ := hBS
  obtain ⟨hIdxA, hRootA⟩ := hBA
  have hc := input_chain iv i hds hda hNA (hNC trivial) hTL hRootS hEqS hLH hRootA hEqA hNull
  exact ⟨⟨⟨hds, hda, hVal, hIdxS, hc.1.1, hIdxA, hc.1.2⟩, hc.2⟩, Or.inr trivial⟩

theorem output_chain
    (x : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (j : Fin mOutputs) {c : F}
    (hC : c = poseidon params_t3 #v[PP.NoteCommitment.precommitmentOf x.outputNoteAddressHash[j]
      x.tokenId x.outputValue[j] 0, x.outputLabel[j]]) :
    c = outputCommitmentOf x j := hC

theorem outputNote_sound (env : Environment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (iv : Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F)
    (hE : eval env input = iv) (j : Fin mOutputs) (k : ℕ)
    (h : Operations.forAllNoOffset (PP.ValueConservation.SC env) (outputNote input j k).2) :
    (iv.outputValue[j].val < 2^128 ∧
      Expression.eval env (outputNote input j k).1 = outputCommitmentOf iv j) ∧
    Operations.forAllNoOffset (PP.ValueConservation.RC env) (outputNote input j k).2 := by
  have hE2 : ProvableStruct.eval env input = iv := by
    simp only [circuit_norm] at hE; exact hE
  simp only [PP.ValueConservation.SC, PP.ValueConservation.RC, outputNote, circuit_norm,
    Circomlib.Num2Bits.circuit, noteCommitment_output, hE2] at h ⊢
  obtain ⟨⟨hVal, -⟩, hNC⟩ := h
  exact ⟨⟨hVal, output_chain iv j (hNC trivial)⟩, Or.inr trivial⟩

theorem nP2 : params_t2.nPartial = 56 := rfl
theorem nP3 : params_t3.nPartial = 57 := rfl
theorem nP4 : params_t4.nPartial = 56 := rfl
theorem nP5 : Specs.PoseidonOptimized.params_t5.nPartial = 60 := rfl

theorem inputNote_localLength' (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (n : ℕ) :
    Operations.localLength (inputNote hS hA input i n).2 =
      3329 + 502 * stateMaxDepth + 502 * associationSetMaxDepth :=
  inputNote_localLength hS hA input i n

theorem outputNote_localLength'
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (n : ℕ) :
    Operations.localLength (outputNote input j n).2 = 128 + 1197 :=
  outputNote_localLength input j n

theorem ite_pos_mul (n c : ℕ) [Decidable (0 < n)] : (if 0 < n then n * c else 0) = n * c := by
  split_ifs with h
  · rfl
  · rw [Nat.eq_zero_of_not_pos h, Nat.zero_mul]

theorem inputNote_output (hS : 2^stateMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME) (env : Environment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (i : Fin nInputs) (k : ℕ) :
    Expression.eval env (inputNote hS hA input i k).1 =
      env.get (k + 3328 + 502 * stateMaxDepth + 502 * associationSetMaxDepth) := by
  have hL := inputNote_localLength hS hA input i k
  simp only [Circuit.localLength] at hL
  rw [show k + 3328 + 502 * stateMaxDepth + 502 * associationSetMaxDepth =
    k + (3329 + 502 * stateMaxDepth + 502 * associationSetMaxDepth) - 1 by omega, ← hL]
  simp only [inputNote, circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.BinaryMerkleRoot.circuit, noteCommitment_output,
    noteCommitment_localLength]
  refine congrArg env.get ?_
  omega

theorem outputNote_output (env : Environment F)
    (input : Var (Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth) F)
    (j : Fin mOutputs) (k : ℕ) :
    Expression.eval env (outputNote input j k).1 = env.get (k + 128 + 1196) := by
  simp only [outputNote, circuit_norm, Circomlib.Num2Bits.circuit, noteCommitment_output]

theorem keystore_chain {owner nk rk idx dep root d d' l l' r r' : F}
    {sib : Vector F keystoreMaxDepth}
    (hAuth : d = poseidon params_t3 #v[0, rk]) (hd : d' = d)
    (hLeaf : l = poseidon params_t4 #v[owner, PP.KeystoreLeaf.nullifyingKeyHashOf nk, d'])
    (hl : l' = l) (hdep : dep.val ≤ keystoreMaxDepth)
    (hRoot : r = if dep.val ≤ keystoreMaxDepth then
      PP.BinaryMerkleRoot.nodeAt l' sib (Utils.Bits.fieldToBits keystoreMaxDepth idx) dep.val else 0)
    (hr : r' = r) (hEq : r' = root) :
    root = PP.BinaryMerkleRoot.nodeAt
      (poseidon params_t4 #v[owner, PP.KeystoreLeaf.nullifyingKeyHashOf nk, poseidon params_t3 #v[0, rk]])
      sib (Utils.Bits.fieldToBits keystoreMaxDepth idx) dep.val := by
  subst hAuth hd hLeaf hl hEq hr
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdep)] at hRoot
  exact hRoot

theorem token_consistency {a t t' z z' : F} (hz : z = if a = 0 then 1 else 0) (hzz : z' = z)
    (h : (t - t') * (1 - z') = 0) : a ≠ 0 → t = t' := by
  intro ha
  subst hzz hz
  rw [ite_eq_right_of_eq_false _ _ (eq_false ha), sub_zero, mul_one] at h
  exact sub_eq_zero.mp h

end Sound

/-- Closes the cell-index equations between the copy's layout terms. -/
local macro "idx_tac" : tactic => `(tactic| first | with_reducible rfl |
  ((try simp only [Sound.ite_pos_mul]) <;>
    (try simp only [Sound.nP2, Sound.nP3, Sound.nP4, Sound.nP5,
      Sound.inputNote_localLength', Sound.outputNote_localLength']) <;> ring))

open Sound in
/-- Soundness of the Transact copy for every `nInputs`, `mOutputs` and depths. Hypotheses are
conditions on the parameters only: `hsize` (ValueConservation), `hS hK hA` (Num2Bits of the tree
indices in CLean), `hSd hKd hAd` (CLean LessEqThan(6) on the constant depth). -/
theorem soundness [NeZero nInputs] [NeZero mOutputs] (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hKd : keystoreMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6) :
    GeneralFormalCircuit.Soundness F
      (Input := Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth)
      (Output := Outputs nInputs mOutputs) (main hsize hS hK hA)
      (fun _ _ => True) (fun input output _ => Spec input output) := by
  circuit_proof_start [Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec, Circomlib.Poseidon.Poseidon2.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit,
    Circomlib.IsZero.circuit]
  obtain ⟨⟨hTok, -⟩, ⟨hTokOut, -⟩, hAuth, hLeaf, hBMR, hEqR, ⟨hD6, -⟩, hLe, hOne, hIn, hOut, hVC,
    hIZ, hTokC, -⟩ := h_holds
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20,
    e21, e22, e23, e24, e25, e26⟩ := h_input
  have hE : eval env (⟨input_var_stateRoot, input_var_keystoreRoot, input_var_associationSetRoot,
      input_var_amountOut, input_var_tokenIdOut, input_var_context, input_var_ownerAddress,
      input_var_privateNullifyingKey, input_var_privateRevocableKey, input_var_keystoreLeafIndex,
      input_var_keystoreSiblings, input_var_keystoreTreeDepth, input_var_noteSecret, input_var_value,
      input_var_label, input_var_tokenId, input_var_stateLeafIndex, input_var_stateSiblings,
      input_var_stateTreeDepth, input_var_associationSetLeafIndex, input_var_associationSetSiblings,
      input_var_associationSetTreeDepth, input_var_timestamp, input_var_outputNoteAddressHash,
      input_var_outputValue, input_var_outputLabel⟩ :
        Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth (Expression F)) =
      (⟨input_stateRoot, input_keystoreRoot, input_associationSetRoot,
      input_amountOut, input_tokenIdOut, input_context, input_ownerAddress,
      input_privateNullifyingKey, input_privateRevocableKey, input_keystoreLeafIndex,
      input_keystoreSiblings, input_keystoreTreeDepth, input_noteSecret, input_value,
      input_label, input_tokenId, input_stateLeafIndex, input_stateSiblings,
      input_stateTreeDepth, input_associationSetLeafIndex, input_associationSetSiblings,
      input_associationSetTreeDepth, input_timestamp, input_outputNoteAddressHash,
      input_outputValue, input_outputLabel⟩ :
        Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth associationSetMaxDepth F) := by
    simp only [circuit_norm, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16,
      e17, e18, e19, e20, e21, e22, e23, e24, e25, e26]
  have hIn' := fun i => inputNote_sound hS hA hSd hAd env _ _ hE i _ (hIn i)
  have hOut' := fun j => outputNote_sound env _ _ hE j _ (hOut j)
  have hkd := depth_le hD6 hKd hLe hOne
  refine ⟨⟨?_, fun i => ?_, fun j => ?_⟩, fun i => (hIn' i).2, fun j => (hOut' j).2⟩
  · unfold InputFacts
    obtain ⟨hIdxK, hRootK⟩ := hBMR
    refine ⟨hTok, hTokOut, hkd, hIdxK, ?_, fun i => (hIn' i).1.1, fun j => (hOut' j).1.1, hVC, ?_⟩
    · exact keystore_chain hAuth (congrArg env.get (by idx_tac)) hLeaf (congrArg env.get (by idx_tac))
        hkd hRootK (congrArg env.get (by idx_tac)) hEqR
    · exact token_consistency hIZ (congrArg env.get (by idx_tac)) hTokC
  · refine Eq.trans (congrArg env.get ?_) ((inputNote_output hS hA env _ i _).symm.trans (hIn' i).1.2)
    simp only [ite_pos_mul]
    simp only [nP2, nP3, nP4, nP5, inputNote_localLength']
    ring
  · refine Eq.trans (congrArg env.get ?_) ((outputNote_output env _ j _).symm.trans (hOut' j).1.2)
    simp only [ite_pos_mul]
    simp only [nP2, nP3, nP4, nP5, inputNote_localLength', outputNote_localLength']
    ring

end PP.Transact
