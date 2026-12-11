import PP.Circuit.ValueConservation

/-!
# Transact mutants: flags, and the flagged ValueConservation

`Flags`: one `Bool` per seeded bug; `true` = the source line is present,
`Flags.copy` = all present. A mutant is the flagged copy with one flag `false`.

`gate b c d`: the statement `c` when `b`, else nothing (`d` stands for the unused result).

`VC.main fl`: `PP.ValueConservation.main` with `range128` gating its three `Num2Bits(128)` loops,
`perLabel` gating the per-label `LessEqThan(128)` and its `=== 1`, `inherit` gating the
`labelInherited` loop; everything else as the copy. `VC.main_copy`: with all three flags on it is
the copy's main (`rfl`). `VC.circuit fl`: bundled with `Spec := True` (only completeness is used:
the mutants are shown accepted) and `VC.ProverAssumptions fl`: what the remaining constraints
need, in field terms; a removed line drops exactly its fact.
-/

namespace PP.Mutants.Transact

open Specs.Poseidon (F BN254_PRIME)

/-- One flag per seeded bug (`true`: the source line is present). -/
structure Flags where
  leafTag : Bool
  depth6 : Bool
  range128 : Bool
  inherit : Bool
  perLabel : Bool
  tokenCons : Bool
deriving DecidableEq

/-- The copy: every line present. -/
def Flags.copy : Flags := ⟨true, true, true, true, true, true⟩

/-- `c` if `b`, else no operation (`d` stands for the unused result). -/
def gate {α : Type} (b : Bool) (c : Circuit F α) (d : α) : Circuit F α :=
  if b then c else pure d

/-- `elaborate_circuit` support: a branch on a decidable proposition, each side explicit. -/
@[explicit_circuit_constructor, implicit_reducible]
def ite_explicit {α : Type} {p : Prop} [Decidable p] {a b : Circuit F α}
    (ea : ExplicitCircuit a) (eb : ExplicitCircuit b) : ExplicitCircuit (if p then a else b) where
  output n := if p then ea.output n else eb.output n
  localLength n := if p then ea.localLength n else eb.localLength n
  operations n := if p then ea.operations n else eb.operations n
  output_eq n := by
    by_cases h : p <;> simp only [h, ↓reduceIte] <;> first | exact ea.output_eq n | exact eb.output_eq n
  localLength_eq n := by
    by_cases h : p <;> simp only [h, ↓reduceIte] <;> first | exact ea.localLength_eq n | exact eb.localLength_eq n
  operations_eq n := by
    by_cases h : p <;> simp only [h, ↓reduceIte] <;> first | exact ea.operations_eq n | exact eb.operations_eq n
  subcircuitsConsistent n := by
    by_cases h : p <;> simp only [h, ↓reduceIte] <;>
      first | exact ea.subcircuitsConsistent n | exact eb.subcircuitsConsistent n
  channelsWithGuarantees n := if p then ea.channelsWithGuarantees n else eb.channelsWithGuarantees n
  channelsLawful n := by
    by_cases h : p <;> simp only [h, ↓reduceIte] <;> first | exact ea.channelsLawful n | exact eb.channelsLawful n

/-- `elaborate_circuit` support for `gate`. -/
@[explicit_circuit_constructor, implicit_reducible]
def gate_explicit {α : Type} {b : Bool} {c : Circuit F α} {d : α} (ec : ExplicitCircuit c) :
    ExplicitCircuit (gate b c d) :=
  ite_explicit (p := b = true) ec ExplicitCircuit.from_pure

namespace VC

open PP.ValueConservation (Inputs rangeCheck rangeCheck_constantLength sumStep inputStep
  outputStep inherited two_pow_129_lt inputStep_localLength outputStep_localLength)

variable {nInputs mOutputs : ℕ} [NeZero nInputs] [NeZero mOutputs]

/-- `PP.ValueConservation.perLabel` with the `LessEqThan(128) === 1` gated by `fl.perLabel`. -/
def perLabel (fl : Flags) (input : Var (Inputs nInputs mOutputs) F) (outIdx : Fin mOutputs) :
    Circuit F (Expression F) := do
  let inputAccum0 <== (0 : Expression F)
  let (inputAccumLast, matchSum) ← Circuit.foldlRange nInputs (inputAccum0, 0) (inputStep input outIdx)
  let outputAccum0 <== (0 : Expression F)
  let outputAccumLast ← Circuit.foldlRange mOutputs outputAccum0 (outputStep input outIdx)
  if fl.perLabel then
    let conservationCheck ← PP.Comparators.LessEqThan.circuit 128 two_pow_129_lt
      (outputAccumLast, inputAccumLast)
    conservationCheck === 1
    return matchSum
  else
    return matchSum

/-- Its cell count; with the flag on it is the copy's `1 + 3n + 1 + 3m + 130`. -/
def perLabelLen (fl : Flags) (nInputs mOutputs : ℕ) : ℕ :=
  1 + 3 * nInputs + 1 + 3 * mOutputs + 130 - (if fl.perLabel then 0 else 130)

open PP.ValueConservation (SC RC CC CW sumFold_eval rangeCheck_complete sumStep_complete
  inputStep_complete outputStep_complete inputStep_sound outputStep_sound inherited_complete
  natCast_ne_zero_of_lt inputStep_output outputStep_output inputStep_localLength'
  outputStep_localLength' foldlAcc_inputStep foldlAcc_outputStep foldl_fst foldl_single
  foldl_snd_eval acc_value rangeCheck_computable sumStep_computable inputStep_computable
  outputStep_computable inherited_computable eq_cw foldlAcc_sumStep sumFold_computable
  sumStep_localLength')

omit [NeZero nInputs] [NeZero mOutputs] in
/-- With the flag on, the flagged `perLabel` is the copy's. -/
theorem perLabel_true (fl : Flags) (h : fl.perLabel = true) :
    perLabel (nInputs := nInputs) (mOutputs := mOutputs) fl = PP.ValueConservation.perLabel := by
  obtain ⟨_, _, _, _, pl, _⟩ := fl
  subst h
  rfl

omit [NeZero nInputs] [NeZero mOutputs] in
theorem perLabel_localLength (fl : Flags) (input : Var (Inputs nInputs mOutputs) F)
    (outIdx : Fin mOutputs) (n : ℕ) :
    (perLabel fl input outIdx).localLength n = perLabelLen fl nInputs mOutputs := by
  obtain ⟨_, _, _, _, pl, _⟩ := fl
  cases pl
  · simp only [perLabel, perLabelLen, Bool.false_eq_true, ↓reduceIte,
      Circuit.foldlRange.localLength_eq, inputStep_localLength, outputStep_localLength,
      circuit_norm]
    try split_ifs
    all_goals omega
  · rw [perLabel_true _ rfl, PP.ValueConservation.perLabel_localLength]
    simp [perLabelLen]

def main (fl : Flags) (input : Var (Inputs nInputs mOutputs) F) : Circuit F (Var unit F) := do
  -- range checks
  gate fl.range128 (Circuit.forEach input.inputValues rangeCheck rangeCheck_constantLength) ()
  gate fl.range128 (Circuit.forEach input.outputValues rangeCheck rangeCheck_constantLength) ()
  gate fl.range128 (rangeCheck input.amountOut) ()
  -- global value conservation
  let totalIn ← Circuit.foldlRange (nInputs - 1) (input.inputValues[0]'(Nat.pos_of_neZero nInputs))
    (sumStep input.inputValues (Nat.pos_of_neZero nInputs))
  let outputSumLast ← Circuit.foldlRange (mOutputs - 1) (input.outputValues[0]'(Nat.pos_of_neZero mOutputs))
    (sumStep input.outputValues (Nat.pos_of_neZero mOutputs))
  let totalOut <== outputSumLast + input.amountOut
  totalIn === totalOut
  -- per-label value conservation
  let matchSumPerOutput ← Circuit.mapFinRange mOutputs (perLabel fl input)
    ⟨perLabelLen fl nInputs mOutputs, perLabel_localLength fl input⟩
  -- output label inheritance
  gate fl.inherit (Circuit.forEach matchSumPerOutput inherited) ()

/-- With the three flags on, the flagged main is the copy's. -/
theorem main_copy (lt dp tc : Bool) :
    main (nInputs := nInputs) (mOutputs := mOutputs) ⟨lt, dp, true, true, true, tc⟩ =
      PP.ValueConservation.main := rfl

instance elaborated (fl : Flags) : ElaboratedCircuit F (Inputs nInputs mOutputs) unit (main fl) := by
  elaborate_circuit

/-- Field sum of the values whose label is `l` (what the per-label accumulators compute). -/
def fieldLabelSum {k : ℕ} (values labels : Vector F k) (l : F) : F :=
  ∑ i : Fin k, values[i] * (if labels[i] = l then 1 else 0)

/-- What the constraints left in `main fl` need from an honest prover. -/
def ProverAssumptions (fl : Flags) (input : Inputs nInputs mOutputs F) : Prop :=
  (fl.range128 = true →
    (∀ i : Fin nInputs, input.inputValues[i].val < 2^128) ∧
    (∀ j : Fin mOutputs, input.outputValues[j].val < 2^128) ∧
    input.amountOut.val < 2^128) ∧
  (∑ i : Fin nInputs, input.inputValues[i]) =
    (∑ j : Fin mOutputs, input.outputValues[j]) + input.amountOut ∧
  (fl.perLabel = true → ∀ o : Fin mOutputs,
    (fieldLabelSum input.outputValues input.outputLabels input.outputLabels[o] + (2^128 : F) -
      (fieldLabelSum input.inputValues input.inputLabels input.outputLabels[o] + 1)).val < 2^128) ∧
  (fl.inherit = true → ∀ o : Fin mOutputs, ∃ i : Fin nInputs,
    input.inputLabels[i] = input.outputLabels[o])


/-! ## Proof helpers -/

theorem gate_true {α : Type} (c : Circuit F α) (d : α) : gate true c d = c := rfl
theorem gate_false {α : Type} (c : Circuit F α) (d : α) : gate false c d = pure d := rfl

theorem rangeCheck_rc (env : Environment F) (v : Expression F) (k : ℕ) :
    Operations.forAllNoOffset (RC env) (rangeCheck v k).2 := by
  simp only [RC, rangeCheck, circuit_norm]
  exact Or.inr trivial

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumStep_rc (env : Environment F) {k : ℕ} (values : Vector (Expression F) k) (hk : 0 < k)
    (prev : Expression F) (j : Fin (k - 1)) (off : ℕ) :
    Operations.forAllNoOffset (RC env) (sumStep values hk prev j off).2 := by
  simp only [RC, sumStep, circuit_norm]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inputStep_rc (env : Environment F) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (st : Expression F × Expression F) (i : Fin nInputs) (off : ℕ) :
    Operations.forAllNoOffset (RC env) (inputStep input o st i off).2 := by
  simp only [RC, inputStep, circuit_norm, Circomlib.IsEqual.circuit]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem outputStep_rc (env : Environment F) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (st : Expression F) (j : Fin mOutputs) (off : ℕ) :
    Operations.forAllNoOffset (RC env) (outputStep input o st j off).2 := by
  simp only [RC, outputStep, circuit_norm, Circomlib.IsEqual.circuit]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inherited_rc (env : Environment F) (e : Expression F) (off : ℕ) :
    Operations.forAllNoOffset (RC env) (inherited e off).2 := by
  simp only [RC, inherited, circuit_norm, Circomlib.IsZero.circuit]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem perLabel_rc (env : Environment F) (fl : Flags) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (k : ℕ) :
    Operations.forAllNoOffset (RC env) (perLabel fl input o k).2 := by
  obtain ⟨_, _, _, _, pl, _⟩ := fl
  cases pl
  · simp only [RC, perLabel, Bool.false_eq_true, ↓reduceIte, circuit_norm]
    repeat' (first
      | with_reducible exact fun i => inputStep_rc env _ _ _ i _
      | with_reducible exact fun j => outputStep_rc env _ _ _ j _
      | with_reducible apply And.intro)
  · rw [perLabel_true _ rfl]
    simp only [RC, PP.ValueConservation.perLabel, circuit_norm]
    repeat' (first
      | with_reducible exact fun i => inputStep_rc env _ _ _ i _
      | with_reducible exact fun j => outputStep_rc env _ _ _ j _
      | with_reducible apply And.intro
      | exact Or.inl rfl)

omit [NeZero nInputs] [NeZero mOutputs] in
theorem perLabel_eval (env : Environment F) (fl : Flags) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (k : ℕ) :
    Expression.eval env (perLabel fl input o k).1 =
      ∑ i : Fin nInputs, env.get (k + 1 + i.val * 3 + 1) := by
  obtain ⟨_, _, _, _, pl, _⟩ := fl
  cases pl
  · simp only [perLabel, Bool.false_eq_true, ↓reduceIte, circuit_norm, inputStep_output,
      inputStep_localLength']
    rw [foldl_snd_eval env (fun j => var ⟨k + 1 + j * 3 + 2⟩) (fun j => var ⟨k + 1 + j * 3 + 1⟩)]
    simp [circuit_norm]
  · rw [perLabel_true _ rfl]
    exact PP.ValueConservation.perLabel_output_eval env input o k

set_option maxRecDepth 8000 in
theorem perLabel_cc (env : ProverEnvironment F) (fl : Flags)
    (input : Var (Inputs nInputs mOutputs) F)
    (iv : Inputs nInputs mOutputs F) (hE : eval env.toEnvironment input = iv) (o : Fin mOutputs)
    (k : ℕ) (hlt : fl.perLabel = true →
      (fieldLabelSum iv.outputValues iv.outputLabels iv.outputLabels[o] + (2^128 : F) -
        (fieldLabelSum iv.inputValues iv.inputLabels iv.outputLabels[o] + 1)).val < 2^128)
    (h : env.UsesLocalWitnessesCompleteness k (perLabel fl input o k).2) :
    (∀ i : Fin nInputs, env.get (k + 1 + i.val * 3 + 1) =
        if iv.inputLabels[i] = iv.outputLabels[o] then 1 else 0) ∧
    Operations.forAllNoOffset (CC env) (perLabel fl input o k).2 := by
  subst hE
  obtain ⟨_, _, _, _, pl, _⟩ := fl
  cases pl
  · simp only [perLabel, Bool.false_eq_true, ↓reduceIte, circuit_norm] at h
    obtain ⟨h0, hIn, h1, hOut⟩ := h
    have hIn' := fun i => inputStep_complete env input o _ i _ (hIn i)
    have hOut' := fun j => outputStep_complete env input o _ j _ (hOut j)
    have hIn'' := fun i => inputStep_sound env.toEnvironment input o _ i _ (hIn' i).1
    simp only [inputStep_localLength', outputStep_localLength', foldlAcc_inputStep,
      foldlAcc_outputStep, inputStep_output, outputStep_output,
      show 0 < nInputs from Nat.pos_of_neZero _, show 0 < mOutputs from Nat.pos_of_neZero _,
      ↓reduceDIte] at hIn' hOut' hIn'' h1
    simp only [CC, perLabel, Bool.false_eq_true, ↓reduceIte, circuit_norm]
    simp only [inputStep_localLength', outputStep_localLength',
      foldlAcc_outputStep, inputStep_output, outputStep_output,
      show 0 < nInputs from Nat.pos_of_neZero _, show 0 < mOutputs from Nat.pos_of_neZero _,
      ↓reduceDIte]
    refine ⟨fun i => ?_, h0, fun i => (hIn' i).2, h1, fun j => (hOut' j).2⟩
    have e := (hIn'' i).1.1
    simp only [circuit_norm] at e ⊢
    exact e
  · rw [perLabel_true _ rfl] at h ⊢
    simp only [PP.ValueConservation.perLabel, circuit_norm] at h
    obtain ⟨h0, hIn, h1, hOut, hLE⟩ := h
    have hIn' := fun i => inputStep_complete env input o _ i _ (hIn i)
    have hOut' := fun j => outputStep_complete env input o _ j _ (hOut j)
    have hIn'' := fun i => inputStep_sound env.toEnvironment input o _ i _ (hIn' i).1
    have hOut'' := fun j => outputStep_sound env.toEnvironment input o _ j _ (hOut' j).1
    simp only [inputStep_localLength', outputStep_localLength', foldlAcc_inputStep,
      foldlAcc_outputStep, inputStep_output, outputStep_output,
      show 0 < nInputs from Nat.pos_of_neZero _, show 0 < mOutputs from Nat.pos_of_neZero _,
      ↓reduceDIte] at hIn' hOut' hIn'' hOut'' h1 hLE
    have hX : Expression.eval env.toEnvironment (Fin.foldl mOutputs (fun _ (i : Fin mOutputs) =>
        (var ⟨k + 1 + nInputs * 3 + 1 + i.val * 3 + 2⟩ : Expression F)) (var ⟨k + 1 + nInputs * 3⟩)) =
        ∑ j : Fin mOutputs, (eval env.toEnvironment input).outputValues[j] *
          (if (eval env.toEnvironment input).outputLabels[j] =
            (eval env.toEnvironment input).outputLabels[o] then 1 else 0) := by
      rw [foldl_single (fun j => var ⟨k + 1 + nInputs * 3 + 1 + j * 3 + 2⟩)]
      exact acc_value env.toEnvironment (k + 1 + nInputs * 3 + 1) (var ⟨k + 1 + nInputs * 3⟩) _ h1
        (fun j => by
          have e := (hOut'' j).1.2
          rw [(hOut'' j).1.1] at e
          exact e)
    have hY : Expression.eval env.toEnvironment (Fin.foldl nInputs (fun acc (i : Fin nInputs) =>
        ((var ⟨k + 1 + i.val * 3 + 2⟩ : Expression F), acc.2 + var ⟨k + 1 + i.val * 3 + 1⟩))
        ((var ⟨k⟩ : Expression F), (0 : Expression F))).1 =
        ∑ i : Fin nInputs, (eval env.toEnvironment input).inputValues[i] *
          (if (eval env.toEnvironment input).inputLabels[i] =
            (eval env.toEnvironment input).outputLabels[o] then 1 else 0) := by
      rw [foldl_fst (fun j => var ⟨k + 1 + j * 3 + 2⟩) (fun j => var ⟨k + 1 + j * 3 + 1⟩)]
      exact acc_value env.toEnvironment (k + 1) (var ⟨k⟩) _ h0 (fun i => by
        have e := (hIn'' i).1.2
        rw [(hIn'' i).1.1] at e
        exact e)
    rw [hX, hY] at hLE
    have hlt' := hlt rfl
    have hPA := lt_trans hlt' (show (2:ℕ)^128 < 2^(128+1) by norm_num)
    obtain ⟨-, hout⟩ := (hLE hPA).1 trivial
    simp only [CC, PP.ValueConservation.perLabel, circuit_norm]
    simp only [inputStep_localLength', outputStep_localLength',
      foldlAcc_outputStep, inputStep_output, outputStep_output,
      show 0 < nInputs from Nat.pos_of_neZero _, show 0 < mOutputs from Nat.pos_of_neZero _,
      ↓reduceDIte]
    rw [hX, hY, hout]
    refine ⟨fun i => ?_, h0, fun i => (hIn' i).2, h1, fun j => (hOut' j).2, hPA, ite_eq_left hlt'⟩
    have e := (hIn'' i).1.1
    simp only [circuit_norm] at e ⊢
    exact e

theorem perLabel_cw (env env' : ProverEnvironment F) (P : Prop) (fl : Flags)
    (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs) (k : ℕ)
    (hI : P → ∀ i : Fin nInputs,
      input.inputValues[i].eval env.toEnvironment = input.inputValues[i].eval env'.toEnvironment ∧
      input.inputLabels[i].eval env.toEnvironment = input.inputLabels[i].eval env'.toEnvironment)
    (hO : P → ∀ j : Fin mOutputs,
      input.outputValues[j].eval env.toEnvironment = input.outputValues[j].eval env'.toEnvironment ∧
      input.outputLabels[j].eval env.toEnvironment = input.outputLabels[j].eval env'.toEnvironment) :
    Operations.forAll k (CW env env' P) (perLabel fl input o k).2 := by
  obtain ⟨_, _, _, _, pl, _⟩ := fl
  cases pl
  · simp only [CW, circuit_norm, perLabel, Bool.false_eq_true, ↓reduceIte]
    simp only [inputStep_localLength', outputStep_localLength', foldlAcc_outputStep,
      inputStep_output, outputStep_output,
      show 0 < nInputs from Nat.pos_of_neZero _, show 0 < mOutputs from Nat.pos_of_neZero _,
      ↓reduceDIte]
    refine ⟨fun _ => ?_, fun i => ?_, fun _ => ?_, fun j => ?_⟩
    · exact eq_cw env env' _ _ _ _ rfl
    · apply inputStep_computable
      intro hP hA
      refine ⟨?_, (hI hP i).1, (hI hP i).2, (hO hP o).2⟩
      rw [foldlAcc_inputStep]
      split_ifs
      · simp only [circuit_norm]
        exact hA.get_eq (by omega)
      · simp only [circuit_norm]
        exact hA.get_eq (by omega)
    · exact eq_cw env env' _ _ _ _ (by
        simp only [Circuit.foldlRange.localLength_eq, inputStep_localLength, circuit_norm]
        try split_ifs
        all_goals omega)
    · apply outputStep_computable
      intro hP hA
      refine ⟨?_, (hO hP j).1, (hO hP j).2, (hO hP o).2⟩
      split_ifs
      · simp only [circuit_norm]
        exact hA.get_eq (by omega)
      · simp only [circuit_norm]
        exact hA.get_eq (by omega)
  · rw [perLabel_true _ rfl]
    exact PP.ValueConservation.perLabel_computable env env' P input o k hI hO

omit [NeZero nInputs] [NeZero mOutputs] in
theorem perLabelLen_bound (fl : Flags) (o : Fin mOutputs) :
    1 + 3 * nInputs + 1 ≤ perLabelLen fl nInputs mOutputs ∧
    o.val * perLabelLen fl nInputs mOutputs + perLabelLen fl nInputs mOutputs ≤
      mOutputs * perLabelLen fl nInputs mOutputs := by
  refine ⟨?_, ?_⟩
  · unfold perLabelLen
    split <;> omega
  · have := Nat.mul_le_mul_right (perLabelLen fl nInputs mOutputs) (Nat.succ_le_of_lt o.isLt)
    rw [Nat.succ_mul] at this
    exact this

/-! ## Channel lists (all empty) -/

theorem shallowInteractions_nil_of (ops : Operations F) (h : ops.shallowChannels = []) :
    ops.shallowInteractions = [] := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp_all [Operations.shallowInteractions, Operations.shallowChannels]

theorem rcl_of_nil (ops : Operations F) (G : List (RawChannel F))
    (h1 : ops.subcircuitChannelsWithRequirements = []) (h2 : ops.shallowChannels = []) :
    ops.RequirementsChannelsLawful G [] := by
  have h3 := shallowInteractions_nil_of ops h2
  refine ⟨by simp [h1], fun c hc => by simp [h2] at hc, fun env _ => ?_⟩
  rw [Operations.inChannelsOrRequirements_iff_forall_mem, h3]
  intro i hi
  cases hi

theorem rangeCheck_ch (v : Expression F) (k : ℕ) :
    Operations.subcircuitChannelsWithRequirements (rangeCheck v k).2 = [] ∧
      Operations.shallowChannels (rangeCheck v k).2 = [] := by
  constructor <;> (try simp only [rangeCheck, circuit_norm]) <;> first | rfl | simp

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumStep_ch {k : ℕ} (values : Vector (Expression F) k) (hk : 0 < k)
    (prev : Expression F) (j : Fin (k - 1)) (off : ℕ) :
    Operations.subcircuitChannelsWithRequirements (sumStep values hk prev j off).2 = [] ∧
      Operations.shallowChannels (sumStep values hk prev j off).2 = [] := by
  constructor <;> (try simp only [sumStep, circuit_norm]) <;> first | rfl | simp

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inputStep_ch (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (st : Expression F × Expression F) (i : Fin nInputs) (off : ℕ) :
    Operations.subcircuitChannelsWithRequirements (inputStep input o st i off).2 = [] ∧
      Operations.shallowChannels (inputStep input o st i off).2 = [] := by
  constructor <;> (try simp only [inputStep, circuit_norm, Circomlib.IsEqual.circuit]) <;>
    first | rfl | simp

omit [NeZero nInputs] [NeZero mOutputs] in
theorem outputStep_ch (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (st : Expression F) (j : Fin mOutputs) (off : ℕ) :
    Operations.subcircuitChannelsWithRequirements (outputStep input o st j off).2 = [] ∧
      Operations.shallowChannels (outputStep input o st j off).2 = [] := by
  constructor <;> (try simp only [outputStep, circuit_norm, Circomlib.IsEqual.circuit]) <;>
    first | rfl | simp

theorem inherited_ch (e : Expression F) (off : ℕ) :
    Operations.subcircuitChannelsWithRequirements (inherited e off).2 = [] ∧
      Operations.shallowChannels (inherited e off).2 = [] := by
  constructor <;> (try simp only [inherited, circuit_norm, Circomlib.IsZero.circuit]) <;>
    first | rfl | simp

omit [NeZero nInputs] [NeZero mOutputs] in
theorem perLabel_ch (fl : Flags) (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs)
    (k : ℕ) :
    Operations.subcircuitChannelsWithRequirements (perLabel fl input o k).2 = [] ∧
      Operations.shallowChannels (perLabel fl input o k).2 = [] := by
  obtain ⟨_, _, _, _, pl, _⟩ := fl
  cases pl
  · constructor <;>
      (try simp only [perLabel, Bool.false_eq_true, ↓reduceIte, circuit_norm, inputStep_ch,
        outputStep_ch]) <;> first | rfl | simp
  · rw [perLabel_true _ rfl]
    constructor <;>
      (try simp only [PP.ValueConservation.perLabel, circuit_norm, inputStep_ch, outputStep_ch]) <;>
      first | rfl | simp

set_option hygiene false in
/-- Soundness of one flag case (`hr`, `hi` in context). -/
local macro "vc_sound" : tactic => `(tactic| (
  circuit_proof_start [hr, hi, gate_true, gate_false]
  repeat' (first
    | with_reducible exact trivial
    | with_reducible exact fun i => rangeCheck_rc env _ _
    | with_reducible exact rangeCheck_rc env _ _
    | with_reducible exact fun i => sumStep_rc env _ _ _ _ _
    | with_reducible exact fun o => perLabel_rc env fl _ o _
    | with_reducible exact fun o => inherited_rc env _ _
    | with_reducible apply And.intro)))

theorem soundness_ff (fl : Flags) (hr : fl.range128 = false) (hi : fl.inherit = false) :
    GeneralFormalCircuit.Soundness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun _ _ => True) (fun _ _ _ => True) := by
  vc_sound

theorem soundness_ft (fl : Flags) (hr : fl.range128 = false) (hi : fl.inherit = true) :
    GeneralFormalCircuit.Soundness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun _ _ => True) (fun _ _ _ => True) := by
  vc_sound

theorem soundness_tf (fl : Flags) (hr : fl.range128 = true) (hi : fl.inherit = false) :
    GeneralFormalCircuit.Soundness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun _ _ => True) (fun _ _ _ => True) := by
  vc_sound

theorem soundness_tt (fl : Flags) (hr : fl.range128 = true) (hi : fl.inherit = true) :
    GeneralFormalCircuit.Soundness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun _ _ => True) (fun _ _ _ => True) := by
  vc_sound

theorem soundness (fl : Flags) :
    GeneralFormalCircuit.Soundness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun _ _ => True) (fun _ _ _ => True) := by
  cases hr : fl.range128 <;> cases hi : fl.inherit
  · exact soundness_ff fl hr hi
  · exact soundness_ft fl hr hi
  · exact soundness_tf fl hr hi
  · exact soundness_tt fl hr hi

set_option hygiene false in
/-- Completeness of one flag case: the common start. -/
local macro "vc_comp" : tactic => `(tactic| (
  circuit_proof_start [hr, hi, gate_true, gate_false]
  have hn : nInputs < 2^64 := lt_of_le_of_lt (Nat.le_add_right _ _) hsize
  obtain ⟨hIV, hIL, hOV, hOL, hAmt⟩ := h_input
  have hE : eval env.toEnvironment (⟨input_var_inputValues, input_var_inputLabels,
      input_var_outputValues, input_var_outputLabels, input_var_amountOut⟩ :
        Inputs nInputs mOutputs (Expression F)) =
      (⟨input_inputValues, input_inputLabels, input_outputValues, input_outputLabels,
        input_amountOut⟩ : Inputs nInputs mOutputs F) := by
    simp only [circuit_norm, hIV, hIL, hOV, hOL, hAmt]
  have hval : ∀ {k : ℕ} (vs : Vector (Expression F) k) (ws : Vector F k),
      eval env.toEnvironment vs = ws →
        ∀ i : Fin k, Expression.eval env.toEnvironment vs[i] = ws[i] := by
    intro k vs ws h i
    rw [← h]
    simp [circuit_norm]))

theorem completeness_ff (fl : Flags) (hsize : nInputs + mOutputs < 2^64)
    (hr : fl.range128 = false) (hi : fl.inherit = false) :
    GeneralFormalCircuit.Completeness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun input _ _ => ProverAssumptions fl input) (fun _ _ _ => True) := by
  vc_comp
  obtain ⟨eSin, eSout, eTot, ePer⟩ := h_env
  obtain ⟨hF, hP⟩ := h_assumptions
  have sIn' := fun i => sumStep_complete env _ _ _ _ _ (eSin i)
  have sOut' := fun i => sumStep_complete env _ _ _ _ _ (eSout i)
  have sIn := sumFold_eval env.toEnvironment _ _ hIV _ _ (fun i => (sIn' i).1)
  have sOut := sumFold_eval env.toEnvironment _ _ hOV _ _ (fun i => (sOut' i).1)
  have pl := fun o => perLabel_cc env fl _ _ hE o _ (fun h => hP h o) (ePer o)
  refine ⟨fun i => (sIn' i).2, fun j => (sOut' j).2, eTot, ?_, fun o => (pl o).2⟩
  · rw [eTot]
    exact sIn.trans (hF.trans (congrArg (· + input_amountOut) sOut.symm))

theorem completeness_ft (fl : Flags) (hsize : nInputs + mOutputs < 2^64)
    (hr : fl.range128 = false) (hi : fl.inherit = true) :
    GeneralFormalCircuit.Completeness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun input _ _ => ProverAssumptions fl input) (fun _ _ _ => True) := by
  vc_comp
  obtain ⟨eSin, eSout, eTot, ePer, eInh⟩ := h_env
  obtain ⟨hF, hP, hI⟩ := h_assumptions
  have sIn' := fun i => sumStep_complete env _ _ _ _ _ (eSin i)
  have sOut' := fun i => sumStep_complete env _ _ _ _ _ (eSout i)
  have sIn := sumFold_eval env.toEnvironment _ _ hIV _ _ (fun i => (sIn' i).1)
  have sOut := sumFold_eval env.toEnvironment _ _ hOV _ _ (fun i => (sOut' i).1)
  have pl := fun o => perLabel_cc env fl _ _ hE o _ (fun h => hP h o) (ePer o)
  refine ⟨fun i => (sIn' i).2, fun j => (sOut' j).2, eTot, ?_, fun o => (pl o).2, fun o => ?_⟩
  · rw [eTot]
    exact sIn.trans (hF.trans (congrArg (· + input_amountOut) sOut.symm))
  · apply inherited_complete env _ _ (eInh o)
    rw [perLabel_eval, Finset.sum_congr rfl (fun i _ => (pl o).1 i), Finset.sum_boole]
    obtain ⟨i, hli⟩ := hI o
    refine natCast_ne_zero_of_lt (Finset.card_pos.mpr ⟨i, ?_⟩)
      (lt_of_le_of_lt (Finset.card_filter_le _ _) ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hli
    · rw [Finset.card_univ, Fintype.card_fin]
      exact hn

theorem completeness_tf (fl : Flags) (hsize : nInputs + mOutputs < 2^64)
    (hr : fl.range128 = true) (hi : fl.inherit = false) :
    GeneralFormalCircuit.Completeness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun input _ _ => ProverAssumptions fl input) (fun _ _ _ => True) := by
  vc_comp
  obtain ⟨eRin, eRout, eRamt, eSin, eSout, eTot, ePer⟩ := h_env
  obtain ⟨hR, hF, hP⟩ := h_assumptions
  obtain ⟨hRin, hRout, hRamt⟩ := hR
  have sIn' := fun i => sumStep_complete env _ _ _ _ _ (eSin i)
  have sOut' := fun i => sumStep_complete env _ _ _ _ _ (eSout i)
  have sIn := sumFold_eval env.toEnvironment _ _ hIV _ _ (fun i => (sIn' i).1)
  have sOut := sumFold_eval env.toEnvironment _ _ hOV _ _ (fun i => (sOut' i).1)
  have pl := fun o => perLabel_cc env fl _ _ hE o _ (fun h => hP h o) (ePer o)
  refine ⟨fun i => rangeCheck_complete env _ _ (by
        rw [show Expression.eval env.toEnvironment input_var_inputValues[i.val] = input_inputValues[i]
          from hval _ _ hIV i]
        exact hRin i),
      fun j => rangeCheck_complete env _ _ (by
        rw [show Expression.eval env.toEnvironment input_var_outputValues[j.val] = input_outputValues[j]
          from hval _ _ hOV j]
        exact hRout j),
      rangeCheck_complete env _ _ (by rw [hAmt]; exact hRamt),
      fun i => (sIn' i).2, fun j => (sOut' j).2, eTot, ?_, fun o => (pl o).2⟩
  · rw [eTot]
    exact sIn.trans (hF.trans (congrArg (· + input_amountOut) sOut.symm))

theorem completeness_tt (fl : Flags) (hsize : nInputs + mOutputs < 2^64)
    (hr : fl.range128 = true) (hi : fl.inherit = true) :
    GeneralFormalCircuit.Completeness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun input _ _ => ProverAssumptions fl input) (fun _ _ _ => True) := by
  vc_comp
  obtain ⟨eRin, eRout, eRamt, eSin, eSout, eTot, ePer, eInh⟩ := h_env
  obtain ⟨hR, hF, hP, hI⟩ := h_assumptions
  obtain ⟨hRin, hRout, hRamt⟩ := hR
  have sIn' := fun i => sumStep_complete env _ _ _ _ _ (eSin i)
  have sOut' := fun i => sumStep_complete env _ _ _ _ _ (eSout i)
  have sIn := sumFold_eval env.toEnvironment _ _ hIV _ _ (fun i => (sIn' i).1)
  have sOut := sumFold_eval env.toEnvironment _ _ hOV _ _ (fun i => (sOut' i).1)
  have pl := fun o => perLabel_cc env fl _ _ hE o _ (fun h => hP h o) (ePer o)
  refine ⟨fun i => rangeCheck_complete env _ _ (by
        rw [show Expression.eval env.toEnvironment input_var_inputValues[i.val] = input_inputValues[i]
          from hval _ _ hIV i]
        exact hRin i),
      fun j => rangeCheck_complete env _ _ (by
        rw [show Expression.eval env.toEnvironment input_var_outputValues[j.val] = input_outputValues[j]
          from hval _ _ hOV j]
        exact hRout j),
      rangeCheck_complete env _ _ (by rw [hAmt]; exact hRamt),
      fun i => (sIn' i).2, fun j => (sOut' j).2, eTot, ?_, fun o => (pl o).2, fun o => ?_⟩
  · rw [eTot]
    exact sIn.trans (hF.trans (congrArg (· + input_amountOut) sOut.symm))
  · apply inherited_complete env _ _ (eInh o)
    rw [perLabel_eval, Finset.sum_congr rfl (fun i _ => (pl o).1 i), Finset.sum_boole]
    obtain ⟨i, hli⟩ := hI o
    refine natCast_ne_zero_of_lt (Finset.card_pos.mpr ⟨i, ?_⟩)
      (lt_of_le_of_lt (Finset.card_filter_le _ _) ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hli
    · rw [Finset.card_univ, Fintype.card_fin]
      exact hn

theorem completeness (fl : Flags) (hsize : nInputs + mOutputs < 2^64) :
    GeneralFormalCircuit.Completeness F (Input := Inputs nInputs mOutputs) (Output := unit) (main fl)
      (fun input _ _ => ProverAssumptions fl input) (fun _ _ _ => True) := by
  cases hr : fl.range128 <;> cases hi : fl.inherit
  · exact completeness_ff fl hsize hr hi
  · exact completeness_ft fl hsize hr hi
  · exact completeness_tf fl hsize hr hi
  · exact completeness_tt fl hsize hr hi

set_option hygiene false in
/-- Channel lawfulness of one flag case. -/
local macro "vc_rcl" : tactic => `(tactic| (
  apply rcl_of_nil
  all_goals
    simp only [circuit_norm, main, hr, hi, gate_true, gate_false, rangeCheck_ch, sumStep_ch,
      perLabel_ch, inherited_ch]
    try simp))

theorem requirementsChannelsLawful_fff (fl : Flags) (hr : fl.range128 = false)
    (hi : fl.inherit = false) (_hp : fl.perLabel = false) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  vc_rcl

theorem requirementsChannelsLawful_fft (fl : Flags) (hr : fl.range128 = false)
    (hi : fl.inherit = false) (_hp : fl.perLabel = true) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  vc_rcl

theorem requirementsChannelsLawful_ftf (fl : Flags) (hr : fl.range128 = false)
    (hi : fl.inherit = true) (_hp : fl.perLabel = false) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  vc_rcl

theorem requirementsChannelsLawful_ftt (fl : Flags) (hr : fl.range128 = false)
    (hi : fl.inherit = true) (_hp : fl.perLabel = true) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  vc_rcl

theorem requirementsChannelsLawful_tff (fl : Flags) (hr : fl.range128 = true)
    (hi : fl.inherit = false) (_hp : fl.perLabel = false) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  vc_rcl

theorem requirementsChannelsLawful_tft (fl : Flags) (hr : fl.range128 = true)
    (hi : fl.inherit = false) (_hp : fl.perLabel = true) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  vc_rcl

theorem requirementsChannelsLawful_ttf (fl : Flags) (hr : fl.range128 = true)
    (hi : fl.inherit = true) (_hp : fl.perLabel = false) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  vc_rcl

theorem requirementsChannelsLawful_ttt (fl : Flags) (hr : fl.range128 = true)
    (hi : fl.inherit = true) (_hp : fl.perLabel = true) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  vc_rcl

theorem requirementsChannelsLawful (fl : Flags) (input : Var (Inputs nInputs mOutputs) F)
    (offset : ℕ) :
    ((main fl input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs) fl).channelsWithGuarantees [] := by
  cases hr : fl.range128 <;> cases hi : fl.inherit <;> cases hp : fl.perLabel
  · exact requirementsChannelsLawful_fff fl hr hi hp input offset
  · exact requirementsChannelsLawful_fft fl hr hi hp input offset
  · exact requirementsChannelsLawful_ftf fl hr hi hp input offset
  · exact requirementsChannelsLawful_ftt fl hr hi hp input offset
  · exact requirementsChannelsLawful_tff fl hr hi hp input offset
  · exact requirementsChannelsLawful_tft fl hr hi hp input offset
  · exact requirementsChannelsLawful_ttf fl hr hi hp input offset
  · exact requirementsChannelsLawful_ttt fl hr hi hp input offset

theorem computableWitnesses (fl : Flags) :
    FormalCircuitBase.ComputableWitnesses (F := F) (Input := Inputs nInputs mOutputs)
      (Output := unit) (main fl) := by
  rintro n ⟨iv, il, ov, ol, amt⟩ env env'
  have vecEq : ∀ {k : ℕ} (vs : Vector (Expression F) k),
      eval env.toEnvironment vs = eval env'.toEnvironment vs →
      ∀ i : Fin k, Expression.eval env.toEnvironment vs[i] =
        Expression.eval env'.toEnvironment vs[i] := by
    intro k vs h i
    have := congrArg (·[i.val]) h
    simp only [circuit_norm] at this ⊢
    exact this
  cases hr : fl.range128 <;> cases hi : fl.inherit
  all_goals
    simp only [circuit_norm, main, hr, hi, gate_true, gate_false]
    refine ⟨?_, fun _ _ => rfl⟩
  all_goals repeat' first
    | exact fun i => rangeCheck_computable env env' _ _ _ (fun hP _ => vecEq iv hP.1 i)
    | exact fun j => rangeCheck_computable env env' _ _ _ (fun hP _ => vecEq ov hP.2.2.1 j)
    | exact rangeCheck_computable env env' _ _ _ (fun hP _ => hP.2.2.2.2)
    | (intro i
       apply sumStep_computable
       intro hP hA
       simp only [sumStep_localLength', mul_one] at hA
       refine ⟨?_, vecEq iv hP.1 ⟨i.val + 1, by omega⟩⟩
       rw [foldlAcc_sumStep]
       by_cases hj : i.val = 0
       · rw [ite_eq_left hj]
         exact vecEq iv hP.1 ⟨0, Nat.pos_of_neZero _⟩
       · rw [ite_eq_right hj]
         simp only [circuit_norm]
         exact hA.get_eq (by omega))
    | (intro j
       apply sumStep_computable
       intro hP hA
       simp only [sumStep_localLength', mul_one] at hA
       refine ⟨?_, vecEq ov hP.2.2.1 ⟨j.val + 1, by omega⟩⟩
       rw [foldlAcc_sumStep]
       by_cases hj : j.val = 0
       · rw [ite_eq_left hj]
         exact vecEq ov hP.2.2.1 ⟨0, Nat.pos_of_neZero _⟩
       · rw [ite_eq_right hj]
         simp only [circuit_norm]
         exact hA.get_eq (by simp only [sumStep_localLength', mul_one]; omega))
    | (intro hP hA
       rw [sumFold_computable env env' ov _ _ (vecEq ov hP.2.2.1) (hA.of_le ?_), hP.2.2.2.2]
       simp only [sumStep_localLength']
       split_ifs <;> omega)
    | exact fun _ => eq_cw env env' _ _ _ _ (by simp only [circuit_norm])
    | (intro o
       apply perLabel_cw
       · exact fun hP i => ⟨vecEq iv hP.1 i, vecEq il hP.2.1 i⟩
       · exact fun hP j => ⟨vecEq ov hP.2.2.1 j, vecEq ol hP.2.2.2.1 j⟩)
    | (intro o
       apply inherited_computable
       intro hP hA
       rw [perLabel_eval, perLabel_eval]
       apply Finset.sum_congr rfl
       intro i _
       have hb := perLabelLen_bound (nInputs := nInputs) fl o
       exact hA.get_eq (by simp only [perLabel_localLength]; omega))
    | apply And.intro

/-- The flagged main bundled (only completeness is used). -/
def circuit (fl : Flags) (hsize : nInputs + mOutputs < 2^64) :
    GeneralFormalCircuit F (Inputs nInputs mOutputs) unit where
  main := main fl
  elaborated := elaborated fl
  Spec _ _ _ := True
  ProverAssumptions input _ _ := ProverAssumptions fl input
  soundness := soundness fl
  completeness := completeness fl hsize
  requirementsChannelsLawful := requirementsChannelsLawful fl
  computableWitnesses := computableWitnesses fl

end VC

end PP.Mutants.Transact
