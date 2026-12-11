import PP.Top.TransactSound
import PP.Circuit.TransactCompleteness

/-!
# Top theorem, transact part: T10 (an honest transact is accepted)

Against the statement pinned in `lakefile.lean`, for the instantiation of `PP/Main.lean`.

- `computableWitnesses`, `requirementsChannelsLawful`: the two bundle obligations of
  `PP.Transact.main` (CLean's default `computable_witnesses` exceeds its simp step limit here).
  The loop bodies are done once each (`inputNote_cw0`, `outputNote_cw0`, and their outputs).
- `circuit`: the copy at depths `(22, 18, 18)` bundled with `PP.Transact.soundness` and
  `PP.Transact.completeness`; `flat_complete`: inputs meeting `PP.Transact.InputFacts` have an
  environment satisfying the flat constraints of `PP.Main.Transact.ops`
  (`GeneralFormalCircuit.exists_constraintsHold`).
- `honestInputs`: the circuit inputs read from an honest witness and chosen Merkle paths;
  `facts_of_honest`: they meet `InputFacts`.
- `t10`: paths from `PPStatement.membershipComplete` and `PP.Top.pathOf_realizable`, an
  environment from `flat_complete`, outputs from `spec_of_constraints`.
-/

namespace PP.Top.TransactComplete

open Specs.Poseidon (BN254_PRIME)

variable {n m S K A : ℕ} [NeZero n] [NeZero m]

theorem requirementsChannelsLawful (hsize : n + m < 2^64) (hS : 2^S < BN254_PRIME)
    (hK : 2^K < BN254_PRIME) (hA : 2^A < BN254_PRIME)
    (input : Var (PP.Transact.Inputs n m S K A) PP.Main.F) (offset : ℕ) :
    ((PP.Transact.main hsize hS hK hA input).operations offset).RequirementsChannelsLawful
      (PP.Transact.elaborated hsize hS hK hA).channelsWithGuarantees [] := by
  simp only [circuit_norm, seval, PP.Transact.main]
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  have h3 : (Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t3).channelsWithRequirements = [] := rfl
  have h4 : (Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t4).channelsWithRequirements = [] := rfl
  simp [h3, h4]

/-- The plain computability condition: witnesses and subcircuits read only earlier cells. -/
abbrev CWc (env env' : ProverEnvironment PP.Main.F) : Condition PP.Main.F :=
  { witness n _ compute := env.AgreesBelow n env' → compute.eval env = compute.eval env'
    subcircuit n _ subcircuit := subcircuit.ComputableWitnesses n env env' }

omit [NeZero n] [NeZero m] in
theorem inputNote_cw0 (hS : 2^S < BN254_PRIME) (hA : 2^A < BN254_PRIME)
    (input : Var (PP.Transact.Inputs n m S K A) PP.Main.F) (i : Fin n) (off : ℕ)
    (env env' : ProverEnvironment PP.Main.F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (PP.Transact.inputNote hS hA input i off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, PP.Transact.inputNote]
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

omit [NeZero n] [NeZero m] in
theorem outputNote_cw0
    (input : Var (PP.Transact.Inputs n m S K A) PP.Main.F) (j : Fin m) (off : ℕ)
    (env env' : ProverEnvironment PP.Main.F)
    (hI : eval env.toEnvironment input = eval env'.toEnvironment input) :
    Operations.forAll off (CWc env env') (PP.Transact.outputNote input j off).2 := by
  simp only [circuit_norm] at hI
  simp only [CWc, circuit_norm, PP.Transact.outputNote]
  and_intros
  all_goals first
    | apply (config := { synthAssignedInstances := false })
        GeneralFormalCircuit.toSubcircuit_computableWitnesses
    | apply (config := { synthAssignedInstances := false }) FormalCircuit.toSubcircuit_computableWitnesses
  all_goals first
    | (intro hAg
       simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, hI] at hAg ⊢)
    | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit])

omit [NeZero n] [NeZero m] in
theorem inputNote_output_eq (hS : 2^S < BN254_PRIME) (hA : 2^A < BN254_PRIME)
    (input : Var (PP.Transact.Inputs n m S K A) PP.Main.F) (i : Fin n) (off : ℕ)
    (env env' : ProverEnvironment PP.Main.F)
    (hAg : env.AgreesBelow (off + (3329 + 502 * S + 502 * A)) env') :
    Expression.eval env.toEnvironment (PP.Transact.inputNote hS hA input i off).1 =
      Expression.eval env'.toEnvironment (PP.Transact.inputNote hS hA input i off).1 := by
  have hL : Operations.localLength (PP.Transact.inputNote hS hA input i off).2 =
      3329 + 502 * S + 502 * A := PP.Transact.inputNote_localLength hS hA input i off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, PP.Transact.inputNote, Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    Circomlib.Poseidon.Poseidon3.circuit, PP.NoteCommitment.circuit, PP.BinaryMerkleRoot.circuit]
    at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

omit [NeZero n] [NeZero m] in
theorem outputNote_output_eq
    (input : Var (PP.Transact.Inputs n m S K A) PP.Main.F) (j : Fin m) (off : ℕ)
    (env env' : ProverEnvironment PP.Main.F)
    (hAg : env.AgreesBelow (off + (128 + 1197)) env') :
    Expression.eval env.toEnvironment (PP.Transact.outputNote input j off).1 =
      Expression.eval env'.toEnvironment (PP.Transact.outputNote input j off).1 := by
  have hL : Operations.localLength (PP.Transact.outputNote input j off).2 = 128 + 1197 :=
    PP.Transact.outputNote_localLength input j off
  rw [← hL] at hAg
  simp +instances only [circuit_norm, PP.Transact.outputNote, Circomlib.Num2Bits.circuit,
    PP.NoteCommitment.circuit, Circomlib.Poseidon.circuit] at hAg ⊢
  simp (disch := omega) only [hAg.get_eq]

theorem forAll_guard {P : Prop} {env env' : ProverEnvironment PP.Main.F} {k : ℕ}
    {ops : Operations PP.Main.F} (h : P → ops.forAll k (CWc env env')) :
    ops.forAll k
      { witness n _ compute := P → env.AgreesBelow n env' → compute.eval env = compute.eval env'
        subcircuit n _ subcircuit := P → subcircuit.ComputableWitnesses n env env' } := by
  by_cases hP : P
  · refine Operations.forAll_implies k ?_ (h hP)
    exact Operations.forAll_of_forall (fun _ op => by
      cases op <;> simp_all [Condition.implies, Condition.apply]) k ops
  · exact Operations.forAll_of_forall (fun _ op => by
      cases op <;> simp_all [Condition.apply]) k ops

theorem computableWitnesses (hsize : n + m < 2^64) (hS : 2^S < BN254_PRIME)
    (hK : 2^K < BN254_PRIME) (hA : 2^A < BN254_PRIME) :
    FormalCircuitBase.ComputableWitnesses (F := PP.Main.F) (Input := PP.Transact.Inputs n m S K A)
      (Output := PP.Transact.Outputs n m) (PP.Transact.main hsize hS hK hA) := by
  intro off input env env'
  refine ⟨forAll_guard fun hI => ?_, fun hI => ?_⟩
  · simp only [CircuitType.eval_var_prover_to_verifier] at hI
    have hI' := hI
    simp only [circuit_norm] at hI
    simp only [CWc, circuit_norm, PP.Transact.main]
    and_intros
    all_goals first
      | exact fun i => inputNote_cw0 hS hA input i _ env env' hI'
      | exact fun j => outputNote_cw0 input j _ env env' hI'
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
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit, Circomlib.IsZero.circuit,
           hI] at hAg ⊢
         try simp (disch := omega) only [hAg.get_eq])
      | (simp +instances only [circuit_norm, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
           Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit, PP.KeystoreLeaf.circuit,
           PP.BinaryMerkleRoot.circuit, PP.ValueConservation.circuit, Circomlib.IsZero.circuit])
  · intro hAg
    simp only [CircuitType.eval_var_prover_to_verifier] at hI
    simp only [circuit_norm] at hI
    simp only [circuit_norm, PP.Transact.main, PP.Transact.Outputs.mk.injEq] at hAg ⊢
    have hLi : ∀ (i : Fin n) o, Operations.localLength (PP.Transact.inputNote hS hA input i o).2 =
        3329 + 502 * S + 502 * A := fun i o => PP.Transact.inputNote_localLength hS hA input i o
    have hLo : ∀ (j : Fin m) o, Operations.localLength (PP.Transact.outputNote input j o).2 =
        128 + 1197 := fun j o => PP.Transact.outputNote_localLength input j o
    simp only [hLi, hLo] at hAg ⊢
    refine ⟨Vector.ext fun i hi => ?_, Vector.ext fun j hj => ?_⟩
    · simp only [Vector.getElem_mapFinRange]
      have h1 : i * (3329 + 502 * S + 502 * A) + (3329 + 502 * S + 502 * A) ≤
          n * (3329 + 502 * S + 502 * A) := by
        have := Nat.mul_le_mul_right (3329 + 502 * S + 502 * A) (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        exact this
      exact inputNote_output_eq hS hA input ⟨i, hi⟩ _ env env' (hAg.of_le (by omega))
    · simp only [Vector.getElem_mapFinRange]
      have h1 : j * (128 + 1197) + (128 + 1197) ≤ m * (128 + 1197) := by
        have := Nat.mul_le_mul_right (128 + 1197) (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this
        exact this
      exact outputNote_output_eq input ⟨j, hj⟩ _ env env' (hAg.of_le (by omega))

open PP.Main.Transact in
/-- The copied transact circuit at the deployed depths with its two proved theorems, bundled. -/
def circuit (hsize : n + m < 2^64) :
    GeneralFormalCircuit PP.Main.F (PP.Main.Transact.Inputs n m) (PP.Transact.Outputs n m) where
  main := PP.Transact.main hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt
  elaborated := PP.Transact.elaborated hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt
  Spec input out _ := PP.Transact.Spec input out
  ProverAssumptions input _ _ := PP.Transact.ProverAssumptions input
  soundness := PP.Transact.soundness hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt
    (by norm_num [stateDepth]) (by norm_num [keystoreDepth]) (by norm_num [keystoreDepth, aspDepth])
  completeness := PP.Transact.completeness hsize two_pow_22_lt two_pow_18_lt two_pow_18_lt
    (by norm_num [stateDepth]) (by norm_num [keystoreDepth]) (by norm_num [keystoreDepth, aspDepth])
  requirementsChannelsLawful := requirementsChannelsLawful hsize _ _ _
  computableWitnesses := computableWitnesses hsize _ _ _

theorem size_inputs (n m : ℕ) : size (PP.Main.Transact.Inputs n m) = PP.Main.Transact.numInputs n m := by
  simp only [PP.Main.Transact.numInputs, PP.Main.Transact.stateDepth, PP.Main.Transact.keystoreDepth,
    PP.Main.Transact.aspDepth, circuit_norm]
  ring

/-- Every input meeting the prover assumptions has an environment that holds it and satisfies
the flat constraints of `PP.Main.Transact.ops`. -/
theorem flat_complete (hsize : n + m < 2^64) (x : PP.Main.Transact.Inputs n m PP.Main.F)
    (hx : PP.Transact.InputFacts x) :
    ∃ env : Environment PP.Main.F,
      (PP.Main.Transact.ops n m hsize).ConstraintsHold env ∧
      eval env (PP.Main.Transact.inputVars n m) = x := by
  obtain ⟨env, -, -, h_in, h_c, -⟩ := (circuit hsize).exists_constraintsHold x (.empty _) default hx
  refine ⟨env.toEnvironment, ?_, ?_⟩
  · unfold PP.Main.Transact.ops PP.Main.Transact.inputVars
    rw [← size_inputs]
    exact h_c
  · rw [ProvableType.eval_varFromOffset_prover] at h_in
    rw [PP.Main.Transact.inputVars, ProvableType.eval_varFromOffset]
    exact h_in

/-! ## T10: honest inputs, their facts, the signals -/

open Specs.Poseidon (BN254_PRIME)
open PP.Main (H pathOf)
open PP.Main.Transact (stateDepth keystoreDepth aspDepth two_pow_22_lt two_pow_18_lt)
open PPStatement (climb TransactWitness TransactPublic DeployedSize)

/-- The circuit inputs of an honest transact: the witness's values and the chosen paths. -/
def honestInputs {n m : ℕ} (w : TransactWitness n m)
    (τ R RK RA amountOut tokenIdOut ctx : PPStatement.F)
    (ksib : Vector PP.Main.F keystoreDepth) (ki kd : PP.Main.F)
    (ssib : Fin n → Vector PP.Main.F stateDepth) (si sd : Fin n → PP.Main.F)
    (asib : Fin n → Vector PP.Main.F aspDepth) (ai ad : Fin n → PP.Main.F) :
    PP.Main.Transact.Inputs n m PP.Main.F where
  stateRoot := R
  keystoreRoot := RK
  associationSetRoot := RA
  amountOut := amountOut
  tokenIdOut := tokenIdOut
  context := ctx
  ownerAddress := w.owner
  privateNullifyingKey := w.nullifyingKey
  privateRevocableKey := w.revocableKey
  keystoreLeafIndex := ki
  keystoreSiblings := ksib
  keystoreTreeDepth := kd
  noteSecret := Vector.ofFn (α := PP.Main.F) fun i => (w.inputs i).secret
  value := Vector.ofFn (α := PP.Main.F) fun i => (w.inputs i).value
  label := Vector.ofFn (α := PP.Main.F) fun i => (w.inputs i).label
  tokenId := τ
  stateLeafIndex := Vector.ofFn si
  stateSiblings := Vector.ofFn ssib
  stateTreeDepth := Vector.ofFn sd
  associationSetLeafIndex := Vector.ofFn ai
  associationSetSiblings := Vector.ofFn asib
  associationSetTreeDepth := Vector.ofFn ad
  timestamp := Vector.ofFn (α := PP.Main.F) fun i => (w.inputs i).timestamp
  outputNoteAddressHash := Vector.ofFn (α := PP.Main.F) fun j => (w.outputs j).addrHash
  outputValue := Vector.ofFn (α := PP.Main.F) fun j => (w.outputs j).value
  outputLabel := Vector.ofFn (α := PP.Main.F) fun j => (w.outputs j).label

section
variable {n m : ℕ} (w : TransactWitness n m) (τ R RK RA amountOut tokenIdOut ctx : PPStatement.F)
    (ksib : Vector PP.Main.F keystoreDepth) (ki kd : PP.Main.F)
    (ssib : Fin n → Vector PP.Main.F stateDepth) (si sd : Fin n → PP.Main.F)
    (asib : Fin n → Vector PP.Main.F aspDepth) (ai ad : Fin n → PP.Main.F)

local notation "X" => honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad

theorem hi_value (i : Fin n) : (X).value[i] = (w.inputs i).value := by
  exact Vector.getElem_ofFn i.isLt
theorem hi_secret (i : Fin n) : (X).noteSecret[i] = (w.inputs i).secret := by
  exact Vector.getElem_ofFn i.isLt
theorem hi_label (i : Fin n) : (X).label[i] = (w.inputs i).label := by
  exact Vector.getElem_ofFn i.isLt
theorem hi_timestamp (i : Fin n) : (X).timestamp[i] = (w.inputs i).timestamp := by
  exact Vector.getElem_ofFn i.isLt
theorem hi_sli (i : Fin n) : (X).stateLeafIndex[i] = si i := by
  simp [honestInputs]
theorem hi_std (i : Fin n) : (X).stateTreeDepth[i] = sd i := by
  simp [honestInputs]
theorem hi_ss (i : Fin n) : (X).stateSiblings[i] = ssib i := by
  simp [honestInputs]
theorem hi_ali (i : Fin n) : (X).associationSetLeafIndex[i] = ai i := by
  simp [honestInputs]
theorem hi_atd (i : Fin n) : (X).associationSetTreeDepth[i] = ad i := by
  simp [honestInputs]
theorem hi_as (i : Fin n) : (X).associationSetSiblings[i] = asib i := by
  simp [honestInputs]
theorem hi_oah (j : Fin m) : (X).outputNoteAddressHash[j] = (w.outputs j).addrHash := by
  exact Vector.getElem_ofFn j.isLt
theorem hi_ov (j : Fin m) : (X).outputValue[j] = (w.outputs j).value := by
  exact Vector.getElem_ofFn j.isLt
theorem hi_ol (j : Fin m) : (X).outputLabel[j] = (w.outputs j).label := by
  exact Vector.getElem_ofFn j.isLt

theorem hi_owner : (X).ownerAddress = w.owner := rfl
theorem hi_nk : (X).privateNullifyingKey = w.nullifyingKey := rfl
theorem hi_tok : (X).tokenId = τ := rfl

theorem hi_inCommitment (i : Fin n) (htok : (w.inputs i).token = τ) :
    PP.Transact.inputCommitmentOf X i = w.inCommitment H i := by
  unfold PP.Transact.inputCommitmentOf TransactWitness.inCommitment PPStatement.noteCommitment
    PPStatement.commitmentOf PPStatement.precommitment PPStatement.noteAddressHash
    PP.NoteCommitment.precommitmentOf
  simp only [hi_secret, hi_value, hi_label, hi_owner, hi_tok, htok, PP.Main.H,
    PPStatement.METADATA_STANDARD]
  congr

theorem hi_stateLeaf (i : Fin n) (htok : (w.inputs i).token = τ) :
    PP.Transact.stateLeafOf X i =
      PPStatement.commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp := by
  unfold PP.Transact.stateLeafOf PPStatement.commitmentLeaf
  simp only [hi_inCommitment w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i htok,
    hi_timestamp, PP.Main.H]
  congr

theorem hi_outCommitment (j : Fin m) (htok : (w.outputs j).token = τ) :
    PP.Transact.outputCommitmentOf X j = w.outCommitment H j := by
  unfold PP.Transact.outputCommitmentOf TransactWitness.outCommitment PPStatement.noteCommitment
    PPStatement.commitmentOf PPStatement.precommitment PP.NoteCommitment.precommitmentOf
  simp only [hi_oah, hi_ov, hi_ol, hi_tok, htok, PP.Main.H, PPStatement.METADATA_STANDARD]
  congr

theorem hi_keystoreLeaf : PP.Transact.keystoreLeafOf X = w.ownerLeaf H := rfl

end

theorem facts_of_honest {n m : ℕ} {KL SL AL : List PPStatement.F} {w : TransactWitness n m}
    {τ amountOut tokenIdOut : PPStatement.F} (R RK RA ctx : PPStatement.F)
    (hon : PPStatement.TransactHonest H KL SL AL w τ amountOut tokenIdOut)
    (ksib : Vector PP.Main.F keystoreDepth) (ki kd : PP.Main.F)
    (ssib : Fin n → Vector PP.Main.F stateDepth) (si sd : Fin n → PP.Main.F)
    (asib : Fin n → Vector PP.Main.F aspDepth) (ai ad : Fin n → PP.Main.F)
    (hkd : kd.val ≤ keystoreDepth) (hki : ki.val < 2^keystoreDepth)
    (hkr : climb H.h2 (w.ownerLeaf H) (pathOf ksib ki kd) = RK)
    (hsd : ∀ i, (sd i).val ≤ stateDepth) (hsi : ∀ i, (si i).val < 2^stateDepth)
    (hsr : ∀ i, climb H.h2 (PPStatement.commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp)
      (pathOf (ssib i) (si i) (sd i)) = R)
    (had : ∀ i, (ad i).val ≤ aspDepth) (hai : ∀ i, (ai i).val < 2^aspDepth)
    (har : ∀ i, climb H.h2 (PPStatement.labelHash H (w.inputs i).label)
      (pathOf (asib i) (ai i) (ad i)) = RA) :
    PP.Transact.InputFacts
      (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad) := by
  obtain ⟨-, -, -, -, ⟨htokI, htokO, hτ⟩, ⟨hvI, hvO, hsumB⟩, -, hbal, ⟨hlab, hinh⟩, hpay, -, -⟩ := hon
  have hin : w.inSum τ = ∑ i : Fin n, (w.inputs i).value.val :=
    Finset.sum_congr rfl fun i _ => ite_eq_left (htokI i)
  have hout : w.outSum τ = ∑ j : Fin m, (w.outputs j).value.val :=
    Finset.sum_congr rfl fun j _ => ite_eq_left (htokO j)
  refine ⟨hτ, ?_, hkd, hki, ?_, fun i => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j => ?_, ?_, ?_⟩
  · show tokenIdOut.val < 2^160
    rcases hpay with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · rw [ZMod.val_zero]; positivity
    · exact hτ
  · exact hkr.symm.trans (PP.Top.nodeAt_eq_climb _ _ _ _ hkd).symm
  · simp only [hi_std]; exact hsd i
  · simp only [hi_atd]; exact had i
  · simp only [hi_value]; exact hvI i
  · simp only [hi_sli]; exact hsi i
  · simp only [hi_ss, hi_sli, hi_std,
      hi_stateLeaf w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i (htokI i)]
    exact (hsr i).symm.trans (PP.Top.nodeAt_eq_climb _ _ _ _ (hsd i)).symm
  · simp only [hi_ali]; exact hai i
  · simp only [hi_as, hi_ali, hi_atd, hi_label]
    exact (har i).symm.trans (PP.Top.nodeAt_eq_climb _ _ _ _ (had i)).symm
  · simp only [hi_ov]; exact hvO j
  · refine ⟨fun i => ?_, fun j => ?_, ?_, ?_, fun o => ?_, fun o => ?_⟩
    · show (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).value[i].val < 2^128
      simp only [hi_value]; exact hvI i
    · show (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).outputValue[j].val < 2^128
      simp only [hi_ov]; exact hvO j
    · show amountOut.val < 2^128
      have : amountOut.val ≤ w.inSum τ := by rw [hbal]; exact Nat.le_add_left _ _
      exact lt_of_le_of_lt this hsumB
    · show (∑ i : Fin n, (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).value[i].val) =
        (∑ j : Fin m, (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).outputValue[j].val) + amountOut.val
      simp only [hi_value, hi_ov]
      have hb := hbal
      rw [hin, hout] at hb
      exact hb
    · have h1 : ∀ ℓ : PP.Main.F, PP.ValueConservation.labelSum
          (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).outputValue
          (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).outputLabel ℓ =
          w.outSumL τ ℓ := fun ℓ => by
        unfold PP.ValueConservation.labelSum TransactWitness.outSumL
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hi_ov, hi_ol]
        by_cases hl : (w.outputs j).label = ℓ
        · have h' := (hi_ol w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad j).trans hl
          rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true ⟨htokO j, hl⟩)]
          rfl
        · have h' : ¬ _ = ℓ := fun h => hl ((hi_ol w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad j).symm.trans h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false fun h => hl h.2)]
      have h2 : ∀ ℓ : PP.Main.F, PP.ValueConservation.labelSum
          (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).value
          (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).label ℓ =
          w.inSumL τ ℓ := fun ℓ => by
        unfold PP.ValueConservation.labelSum TransactWitness.inSumL
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hi_value, hi_label]
        by_cases hl : (w.inputs i).label = ℓ
        · have h' := (hi_label w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i).trans hl
          rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true ⟨htokI i, hl⟩)]
          rfl
        · have h' : ¬ _ = ℓ := fun h => hl ((hi_label w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i).symm.trans h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false fun h => hl h.2)]
      exact (h1 _).trans_le ((hlab _).trans_eq (h2 _).symm)
    · obtain ⟨i, hi⟩ := hinh o
      refine ⟨i, ?_⟩
      show (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).label[i] =
        (honestInputs w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).outputLabel[o]
      simp only [hi_label, hi_ol]
      exact hi.symm
  · intro h0
    rcases hpay with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h h0
    · exact h.symm

/-- T10: an honest transact is accepted, with the Merkle paths read off the trees. -/
theorem t10 : PPStatement.T10_TransactComplete PP.Main.H TAccepts := by
  intro n m KL SL AL RK R RA w τ amountOut tokenIdOut ctx hRK hR hRA hon
  have hd := hon.sizes
  have hc : 0 < n ∧ 0 < m ∧ n + m < 2^64 :=
    ⟨by omega, by omega, lt_of_le_of_lt (by omega : n + m ≤ 10) (by norm_num)⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨hKmem, -, hKdep⟩ := hon.keystore
  obtain ⟨hSmem, -, hSdep⟩ := hon.state
  obtain ⟨hAmem, -, hAdep⟩ := hon.asp
  have htokI := hon.oneToken.1
  have htokO := hon.oneToken.2.1
  -- the keystore path
  obtain ⟨kp, hkp, hkl⟩ := PPStatement.membershipComplete H.h2 KL _ RK hRK hKmem
  have hkl' : kp.length ≤ keystoreDepth := by have := hkl.trans hKdep; exact this
  obtain ⟨ksib, ki, kd, hkpath, hkd, hki⟩ := PP.Top.pathOf_realizable two_pow_18_lt kp hkl'
  -- the state paths
  have hS1 : ∀ i : Fin n, ∃ p : List (PPStatement.Step PPStatement.F),
      climb H.h2 (PPStatement.commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp) p = R ∧
        p.length ≤ PPStatement.imtDepth SL.length :=
    fun i => PPStatement.membershipComplete H.h2 SL _ R hR (hSmem i)
  choose sp hsp hsl using hS1
  have hS2 : ∀ i : Fin n, ∃ (siblings : Vector PP.Main.F stateDepth) (index depth : PP.Main.F),
      pathOf siblings index depth = sp i ∧ depth.val = (sp i).length ∧ index.val < 2^stateDepth :=
    fun i => PP.Top.pathOf_realizable two_pow_22_lt (sp i) (by have := (hsl i).trans hSdep; exact this)
  choose ssib si sd hspath hsd hsi using hS2
  -- the association-set paths
  have hA1 : ∀ i : Fin n, ∃ p : List (PPStatement.Step PPStatement.F),
      climb H.h2 (PPStatement.labelHash H (w.inputs i).label) p = RA ∧
        p.length ≤ PPStatement.imtDepth AL.length :=
    fun i => PPStatement.membershipComplete H.h2 AL _ RA hRA (hAmem i)
  choose ap hap hal using hA1
  have hA2 : ∀ i : Fin n, ∃ (siblings : Vector PP.Main.F aspDepth) (index depth : PP.Main.F),
      pathOf siblings index depth = ap i ∧ depth.val = (ap i).length ∧ index.val < 2^aspDepth :=
    fun i => PP.Top.pathOf_realizable two_pow_18_lt (ap i) (by have := (hal i).trans hAdep; exact this)
  choose asib ai ad hapath had hai using hA2
  -- the circuit inputs and an environment
  have hx := facts_of_honest R RK RA ctx hon ksib ki kd ssib si sd asib ai ad
    (by rw [hkd]; exact hkl') hki (by rw [hkpath]; exact hkp)
    (fun i => by rw [hsd i]; have := (hsl i).trans hSdep; exact this) hsi
    (fun i => by rw [hspath i]; exact hsp i)
    (fun i => by rw [had i]; have := (hal i).trans hAdep; exact this) hai
    (fun i => by rw [hapath i]; exact hap i)
  obtain ⟨env, hC, hE⟩ := flat_complete hc.2.2 _ hx
  -- the signals
  let s : Fin (n + m + 6) → PPStatement.F := fun k =>
    if h : k.val < n then PPStatement.nullifierHash H w.nullifyingKey (w.inCommitment H ⟨k.val, h⟩)
    else if h' : k.val < n + m then w.outCommitment H ⟨k.val - n, by omega⟩
    else if k.val = n + m then R else if k.val = n + m + 1 then RK
    else if k.val = n + m + 2 then RA else if k.val = n + m + 3 then amountOut
    else if k.val = n + m + 4 then tokenIdOut else ctx
  refine ⟨kp, sp, ap, s, ?_, ?_⟩
  · unfold TransactPublic.ofSignals
    congr 1
    all_goals first | (funext i; simp [s]) | simp [s]
    all_goals (intro h; exact absurd h (by omega))
  · unfold PP.Main.TSig
    rw [dite_eq_left hc]
    refine ⟨env, hC, ?_, ?_⟩
    · simp only []
      rw [hE]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, hkpath, fun i => ?_, fun j => ?_⟩
      · simp [s, honestInputs]
        rfl
      · simp [s, honestInputs]
        rw [dite_eq_right (by omega)]
      · simp [s, honestInputs]
        rw [dite_eq_right (by omega)]
      · simp [s, honestInputs]
        rw [dite_eq_right (by omega)]
      · simp [s, honestInputs]
        rw [dite_eq_right (by omega)]
      · simp [s, honestInputs]
        rw [dite_eq_right (by omega)]
      · simp only [TransactWitness.withPaths, hi_secret w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i, hi_value w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i,
          hi_label w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i, hi_timestamp w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i, hi_ss w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i, hi_sli w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i, hi_std w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i,
          hi_as w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i, hi_ali w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i, hi_atd w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i, (hi_tok w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).trans (htokI i).symm, hspath i, hapath i]
      · simp only [TransactWitness.withPaths, hi_oah w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad j, hi_ov w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad j, hi_ol w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad j,
          (hi_tok w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad).trans (htokO j).symm]
    · have hsp := spec_of_constraints hc.2.2 env hC
      rw [hE] at hsp
      obtain ⟨-, hN, hO⟩ := hsp
      simp only []
      refine ⟨fun i => (hN i).trans ?_, fun j => (hO j).trans ?_⟩
      · simp only [s, Fin.is_lt, dite_true]
        unfold PPStatement.nullifierHash
        simp only [PP.Main.H]
        refine PP.Transact.poseidon3_eq ?_
        simp only [hi_inCommitment w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad i (htokI i), hi_nk w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad]
        rfl
      · simp [s]
        exact hi_outCommitment w τ R RK RA amountOut tokenIdOut ctx ksib ki kd ssib si sd asib ai ad j (htokO j)

end PP.Top.TransactComplete
