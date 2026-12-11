import Clean.Circomlib.Bitify
import Clean.Circomlib.Comparators
import PP.Circuit.Field
import PP.Circuit.Comparators

/-!
# ValueConservation, copied from Privacy Pools v2

Source: `packages/circuits/circuits/templates/helpers/ValueConservation.circom` at `v1.0.2`
(`1ee57b03a7a6a26a4bb70e9b3b49a4ca7fe2f6da`, blob `c1e8b47625`). Line-by-line map:
`docs/mirror-map.md`. The source (161 lines, comments shortened here; the source is the
reference):

```
template ValueConservation(nInputs, mOutputs) {
    signal input inputValues[nInputs];
    signal input inputLabels[nInputs];
    signal input outputValues[mOutputs];
    signal input outputLabels[mOutputs];
    signal input amountOut;

    signal inputSum[nInputs];
    signal outputSum[mOutputs];
    signal totalIn;
    signal totalOut;
    signal inputAccum[mOutputs][nInputs + 1];
    signal outputAccum[mOutputs][mOutputs + 1];
    component ... (declarations only)

    for (var i = 0; i < nInputs; i++) {
        inputValueRangeChecks[i] = Num2Bits(128);
        inputValueRangeChecks[i].in <== inputValues[i];
    }
    for (var o = 0; o < mOutputs; o++) {
        outputValueRangeChecks[o] = Num2Bits(128);
        outputValueRangeChecks[o].in <== outputValues[o];
    }
    amountOutRangeCheck = Num2Bits(128);
    amountOutRangeCheck.in <== amountOut;

    inputSum[0] <== inputValues[0];
    for (var i = 1; i < nInputs; i++) {
        inputSum[i] <== inputSum[i-1] + inputValues[i];
    }
    totalIn <== inputSum[nInputs - 1];

    outputSum[0] <== outputValues[0];
    for (var i = 1; i < mOutputs; i++) {
        outputSum[i] <== outputSum[i-1] + outputValues[i];
    }
    totalOut <== outputSum[mOutputs - 1] + amountOut;

    totalIn === totalOut;

    for (var outIdx = 0; outIdx < mOutputs; outIdx++) {
        inputAccum[outIdx][0] <== 0;
        for (var inIdx = 0; inIdx < nInputs; inIdx++) {
            labelMatches[outIdx][inIdx] = IsEqual();
            labelMatches[outIdx][inIdx].in[0] <== inputLabels[inIdx];
            labelMatches[outIdx][inIdx].in[1] <== outputLabels[outIdx];
            inputAccum[outIdx][inIdx + 1] <== inputAccum[outIdx][inIdx] +
                                               inputValues[inIdx] * labelMatches[outIdx][inIdx].out;
        }
        outputAccum[outIdx][0] <== 0;
        for (var otherOutIdx = 0; otherOutIdx < mOutputs; otherOutIdx++) {
            outputLabelMatches[outIdx][otherOutIdx] = IsEqual();
            outputLabelMatches[outIdx][otherOutIdx].in[0] <== outputLabels[otherOutIdx];
            outputLabelMatches[outIdx][otherOutIdx].in[1] <== outputLabels[outIdx];
            outputAccum[outIdx][otherOutIdx + 1] <== outputAccum[outIdx][otherOutIdx] +
                                                      outputValues[otherOutIdx] * outputLabelMatches[outIdx][otherOutIdx].out;
        }
        conservationChecks[outIdx] = LessEqThan(128);
        conservationChecks[outIdx].in[0] <== outputAccum[outIdx][mOutputs];
        conservationChecks[outIdx].in[1] <== inputAccum[outIdx][nInputs];
        conservationChecks[outIdx].out === 1;
    }

    for (var o = 0; o < mOutputs; o++) {
        var matches = 0;
        for (var i = 0; i < nInputs; i++) {
            matches += labelMatches[o][i].out;
        }
        labelInherited[o] = IsZero();
        labelInherited[o].in <== matches;
        labelInherited[o].out === 0;
    }
}
```

Conventions as in `PP/Circuit/NoteCommitment.lean`: `inputSum[0] <== inputValues[0]`,
`totalIn <== inputSum[nInputs - 1]` and `outputSum[0] <== outputValues[0]` are signal-to-signal
assignments (no witness); every other `<==` from an expression (including `<== 0`) is a new
witness with its constraint. `matches` is a Circom `var`: the expression
`labelMatches[o][0].out + ... + labelMatches[o][nInputs-1].out`. The copy builds that same
expression in the state of the inner `inIdx` loop, next to `inputAccum`, because CLean has no
array of component outputs to re-read later; no witness and no constraint differ.

`LessEqThan(128)` is `PP.Comparators.LessEqThan.circuit`: the same constraints as CLean's
`Circomlib.LessEqThan.circuit`, with a description that holds for inputs of any size
(`PP/Circuit/Comparators.lean`), because the compared sums can exceed `2^128`.
-/

namespace PP.ValueConservation

open Specs.Poseidon (F BN254_PRIME)

theorem two_pow_129_lt : 2^(128+1) < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

structure Inputs (nInputs mOutputs : ℕ) (F : Type) where
  inputValues : Vector F nInputs
  inputLabels : Vector F nInputs
  outputValues : Vector F mOutputs
  outputLabels : Vector F mOutputs
  amountOut : F
deriving ProvableStruct

variable {nInputs mOutputs : ℕ} [NeZero nInputs] [NeZero mOutputs]

/-- Range check of one value (the bodies of the three range-check loops). -/
def rangeCheck (v : Expression F) : Circuit F Unit := do
  let _ ← Circomlib.Num2Bits.circuit 128 two_pow_128_lt v
  return ()

/-- `Num2Bits(128)` has 128 witnesses; stated by hand because the default tactic hits the
recursion limit. -/
instance rangeCheck_constantLength : Circuit.ConstantLength rangeCheck where
  localLength := 128
  localLength_eq _ _ := by
    simp only [rangeCheck, circuit_norm, Circomlib.Num2Bits.circuit]

/-- `inputSum[i] <== inputSum[i-1] + inputValues[i]` for `i = j + 1`. -/
def sumStep {k : ℕ} (values : Vector (Expression F) k) (hk : 0 < k)
    (prev : Expression F) (j : Fin (k - 1)) : Circuit F (Expression F) := do
  let next <== prev + values[j.val + 1]'(by omega)
  return next

/-- Inner loop over `inIdx` for output `outIdx`. State: `(inputAccum[outIdx][inIdx], matchSum)`. -/
def inputStep (input : Var (Inputs nInputs mOutputs) F) (outIdx : Fin mOutputs)
    (state : Expression F × Expression F) (inIdx : Fin nInputs) :
    Circuit F (Expression F × Expression F) := do
  let (acc, matchSum) := state
  let labelMatch ← Circomlib.IsEqual.circuit (input.inputLabels[inIdx], input.outputLabels[outIdx])
  let next <== acc + input.inputValues[inIdx] * labelMatch
  return (next, matchSum + labelMatch)

/-- Inner loop over `otherOutIdx` for output `outIdx`. State: `outputAccum[outIdx][otherOutIdx]`. -/
def outputStep (input : Var (Inputs nInputs mOutputs) F) (outIdx : Fin mOutputs)
    (acc : Expression F) (otherOutIdx : Fin mOutputs) : Circuit F (Expression F) := do
  let outputLabelMatch ← Circomlib.IsEqual.circuit
    (input.outputLabels[otherOutIdx], input.outputLabels[outIdx])
  let next <== acc + input.outputValues[otherOutIdx] * outputLabelMatch
  return next

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inputStep_localLength (input : Var (Inputs nInputs mOutputs) F) (outIdx : Fin mOutputs)
    (state : Expression F × Expression F) (inIdx : Fin nInputs) (n : ℕ) :
    (inputStep input outIdx state inIdx).localLength n = 3 := by
  simp only [inputStep, circuit_norm, Circomlib.IsEqual.circuit]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem outputStep_localLength (input : Var (Inputs nInputs mOutputs) F) (outIdx : Fin mOutputs)
    (acc : Expression F) (otherOutIdx : Fin mOutputs) (n : ℕ) :
    (outputStep input outIdx acc otherOutIdx).localLength n = 3 := by
  simp only [outputStep, circuit_norm, Circomlib.IsEqual.circuit]

/-- One iteration of the per-label loop; returns the `matches` expression (`matchSum`) of this output. -/
def perLabel (input : Var (Inputs nInputs mOutputs) F) (outIdx : Fin mOutputs) :
    Circuit F (Expression F) := do
  let inputAccum0 <== (0 : Expression F)
  let (inputAccumLast, matchSum) ← Circuit.foldlRange nInputs (inputAccum0, 0) (inputStep input outIdx)
  let outputAccum0 <== (0 : Expression F)
  let outputAccumLast ← Circuit.foldlRange mOutputs outputAccum0 (outputStep input outIdx)
  let conservationCheck ← PP.Comparators.LessEqThan.circuit 128 two_pow_129_lt
    (outputAccumLast, inputAccumLast)
  conservationCheck === 1
  return matchSum

omit [NeZero nInputs] [NeZero mOutputs] in
theorem perLabel_localLength (input : Var (Inputs nInputs mOutputs) F) (outIdx : Fin mOutputs)
    (n : ℕ) :
    (perLabel input outIdx).localLength n = 1 + 3 * nInputs + 1 + 3 * mOutputs + 130 := by
  rw [perLabel]
  simp only [Circuit.foldlRange.localLength_eq, inputStep_localLength, outputStep_localLength,
    circuit_norm, PP.Comparators.LessEqThan.circuit, PP.Comparators.LessThan.circuit]
  split_ifs <;> omega

/-- One iteration of the label-inheritance loop. -/
def inherited (matchSum : Expression F) : Circuit F Unit := do
  let labelInherited ← Circomlib.IsZero.circuit matchSum
  labelInherited === 0

def main (input : Var (Inputs nInputs mOutputs) F) : Circuit F (Var unit F) := do
  -- range checks
  Circuit.forEach input.inputValues rangeCheck rangeCheck_constantLength
  Circuit.forEach input.outputValues rangeCheck rangeCheck_constantLength
  rangeCheck input.amountOut
  -- global value conservation
  let totalIn ← Circuit.foldlRange (nInputs - 1) (input.inputValues[0]'(Nat.pos_of_neZero nInputs))
    (sumStep input.inputValues (Nat.pos_of_neZero nInputs))
  let outputSumLast ← Circuit.foldlRange (mOutputs - 1) (input.outputValues[0]'(Nat.pos_of_neZero mOutputs))
    (sumStep input.outputValues (Nat.pos_of_neZero mOutputs))
  let totalOut <== outputSumLast + input.amountOut
  totalIn === totalOut
  -- per-label value conservation
  let matchSumPerOutput ← Circuit.mapFinRange mOutputs (perLabel input)
    ⟨1 + 3 * nInputs + 1 + 3 * mOutputs + 130, perLabel_localLength input⟩
  -- output label inheritance
  Circuit.forEach matchSumPerOutput inherited

/-! ## What the template computes

From the template's comments ("Three invariants") and its range checks. Values are compared as
natural numbers (`ZMod.val`). -/

/-- Sum of the values whose label is `l`. -/
def labelSum {k : ℕ} (values labels : Vector F k) (l : F) : ℕ :=
  ∑ i : Fin k, if labels[i] = l then values[i].val else 0

def Spec (input : Inputs nInputs mOutputs F) : Prop :=
  -- range checks
  (∀ i : Fin nInputs, input.inputValues[i].val < 2^128) ∧
  (∀ j : Fin mOutputs, input.outputValues[j].val < 2^128) ∧
  input.amountOut.val < 2^128 ∧
  -- 1. Global: sum(inputValues) === sum(outputValues) + amountOut
  (∑ i : Fin nInputs, input.inputValues[i].val) =
    (∑ j : Fin mOutputs, input.outputValues[j].val) + input.amountOut.val ∧
  -- 2. Per-Label: for each output label L, sum(inputValues[L]) >= sum(outputValues[L])
  (∀ o : Fin mOutputs,
    labelSum input.outputValues input.outputLabels input.outputLabels[o] ≤
      labelSum input.inputValues input.inputLabels input.outputLabels[o]) ∧
  -- 3. Label inheritance: every outputLabel[j] equals some inputLabel[i]
  (∀ o : Fin mOutputs, ∃ i : Fin nInputs, input.inputLabels[i] = input.outputLabels[o])

/-- What an honest prover supplies: the same three invariants and the range bounds. That the
per-label comparison does not wrap follows from them (a label's surplus is at most `amountOut`),
so nothing more is assumed. -/
def ProverAssumptions (input : Inputs nInputs mOutputs F) : Prop := Spec input

instance elaborated : ElaboratedCircuit F (Inputs nInputs mOutputs) unit main := by
  elaborate_circuit

/-! ## Soundness helpers -/

/-- The condition `circuit_proof_start` puts on the operations in a soundness proof. -/
abbrev SC (env : Environment F) : ConditionNoOffset F :=
  { assert := fun e => Expression.eval env e = 0, lookup := fun l => l.Soundness env,
    interact := fun i => i.Guarantees env, subcircuit := fun {_m} s => s.Assumptions env → s.Spec env }

/-- The requirements condition in the soundness goal. -/
abbrev RC (env : Environment F) : ConditionNoOffset F :=
  { interact := fun i => i.Requirements env,
    subcircuit := fun {_m} s => s.channelsWithRequirements = [] ∨ s.Assumptions env }

theorem rangeCheck_sound (env : Environment F) (v : Expression F) (k : ℕ)
    (h : Operations.forAllNoOffset (SC env) (rangeCheck v k).2) :
    (v.eval env).val < 2^128 ∧ Operations.forAllNoOffset (RC env) (rangeCheck v k).2 := by
  simp only [SC, RC, rangeCheck, circuit_norm] at h ⊢
  have h' := h trivial
  exact ⟨h'.1, Or.inr trivial⟩

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumStep_sound (env : Environment F) {k : ℕ} (values : Vector (Expression F) k) (hk : 0 < k)
    (prev : Expression F) (j : Fin (k - 1)) (off : ℕ)
    (h : Operations.forAllNoOffset (SC env) (sumStep values hk prev j off).2) :
    (env.get off = prev.eval env + (values[j.val + 1]'(by omega)).eval env ∧
      (sumStep values hk prev j off).1 = var ⟨off⟩ ∧
      Operations.localLength (sumStep values hk prev j off).2 = 1) ∧
    Operations.forAllNoOffset (RC env) (sumStep values hk prev j off).2 := by
  simp only [SC, RC, sumStep, circuit_norm] at h ⊢
  exact h

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inputStep_sound (env : Environment F) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (st : Expression F × Expression F) (i : Fin nInputs) (off : ℕ)
    (h : Operations.forAllNoOffset (SC env) (inputStep input o st i off).2) :
    (env.get (off + 1) =
        (if (eval env input).inputLabels[i] = (eval env input).outputLabels[o] then 1 else 0) ∧
      env.get (off + 2) = st.1.eval env + (eval env input).inputValues[i] * env.get (off + 1)) ∧
    Operations.forAllNoOffset (RC env) (inputStep input o st i off).2 := by
  simp only [SC, RC, inputStep, circuit_norm, Circomlib.IsEqual.circuit] at h ⊢
  exact h

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inherited_sound (env : Environment F) (e : Expression F) (off : ℕ)
    (h : Operations.forAllNoOffset (SC env) (inherited e off).2) :
    e.eval env ≠ 0 ∧ Operations.forAllNoOffset (RC env) (inherited e off).2 := by
  simp only [SC, RC, inherited, circuit_norm, Circomlib.IsZero.circuit] at h ⊢
  obtain ⟨h1, h2⟩ := h
  intro he
  simp [he] at h1
  rw [h1] at h2
  exact one_ne_zero h2

omit [NeZero nInputs] [NeZero mOutputs] in
theorem outputStep_sound (env : Environment F) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (st : Expression F) (j : Fin mOutputs) (off : ℕ)
    (h : Operations.forAllNoOffset (SC env) (outputStep input o st j off).2) :
    (env.get (off + 1) =
        (if (eval env input).outputLabels[j] = (eval env input).outputLabels[o] then 1 else 0) ∧
      env.get (off + 2) = st.eval env + (eval env input).outputValues[j] * env.get (off + 1)) ∧
    Operations.forAllNoOffset (RC env) (outputStep input o st j off).2 := by
  simp only [SC, RC, outputStep, circuit_norm, Circomlib.IsEqual.circuit] at h ⊢
  exact h

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inputStep_output (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs)
    (st : Expression F × Expression F) (i : Fin nInputs) (off : ℕ) :
    (inputStep input o st i off).1 = (var ⟨off + 2⟩, st.2 + var ⟨off + 1⟩) := by
  simp only [inputStep, circuit_norm, Circomlib.IsEqual.circuit]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem outputStep_output (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs)
    (st : Expression F) (j : Fin mOutputs) (off : ℕ) :
    (outputStep input o st j off).1 = var ⟨off + 2⟩ := by
  simp only [outputStep, circuit_norm, Circomlib.IsEqual.circuit]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inputStep_localLength' (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs)
    (st : Expression F × Expression F) (i : Fin nInputs) (off : ℕ) :
    Operations.localLength (inputStep input o st i off).2 = 3 :=
  inputStep_localLength input o st i off

omit [NeZero nInputs] [NeZero mOutputs] in
theorem outputStep_localLength' (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs)
    (st : Expression F) (j : Fin mOutputs) (off : ℕ) :
    Operations.localLength (outputStep input o st j off).2 = 3 :=
  outputStep_localLength input o st j off

theorem sum_of_step {n : ℕ} (a : ℕ → F) (x : Fin n → F)
    (h : ∀ i : Fin n, a (i.val + 1) = a i.val + x i) : a n = a 0 + ∑ i, x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc, ← ih (fun i => x i.castSucc) (fun i => h i.castSucc)]
    exact h (Fin.last n)

theorem foldl_fst {n : ℕ} (a b : ℕ → Expression F) (init : Expression F × Expression F) :
    (Fin.foldl n (fun acc (i : Fin n) => (a i.val, acc.2 + b i.val)) init).1 =
      if n = 0 then init.1 else a (n - 1) := by
  cases n with
  | zero => simp
  | succ n => rw [Fin.foldl_succ_last]; simp [Fin.last]

theorem foldl_snd_eval (env : Environment F) {n : ℕ} (a b : ℕ → Expression F)
    (init : Expression F × Expression F) :
    Expression.eval env (Fin.foldl n (fun acc (i : Fin n) => (a i.val, acc.2 + b i.val)) init).2 =
      init.2.eval env + ∑ i : Fin n, (b i.val).eval env := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    have := ih init
    simp only [Fin.val_castSucc, Fin.val_last, circuit_norm] at this ⊢
    rw [this, add_assoc]

theorem foldl_single {n : ℕ} (a : ℕ → Expression F) (init : Expression F) :
    Fin.foldl n (fun _ (i : Fin n) => a i.val) init = if n = 0 then init else a (n - 1) := by
  cases n with
  | zero => simp
  | succ n => rw [Fin.foldl_succ_last]; simp [Fin.last]

/-- The accumulator chain `acc[i+1] = acc[i] + x i` with witnesses at `base + 3 i + 2`. -/
theorem acc_value (env : Environment F) {n : ℕ} (base : ℕ) (init : Expression F) (x : Fin n → F)
    (hinit : init.eval env = 0)
    (hstep : ∀ i : Fin n, env.get (base + i.val * 3 + 2) =
      Expression.eval env (if i.val = 0 then init else var ⟨base + (i.val - 1) * 3 + 2⟩) + x i) :
    Expression.eval env (if n = 0 then init else var ⟨base + (n - 1) * 3 + 2⟩) = ∑ i, x i := by
  have := sum_of_step
    (fun j => Expression.eval env (if j = 0 then init else var ⟨base + (j - 1) * 3 + 2⟩))
    x (fun i => by
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hstep i)
  simp only [↓reduceIte, hinit, zero_add] at this
  exact this

omit [NeZero nInputs] [NeZero mOutputs] in
theorem foldlAcc_inputStep (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs) (base : ℕ)
    (init : Expression F × Expression F) (i : Fin nInputs) :
    (Circuit.FoldlM.foldlAcc base (Vector.finRange nInputs) (inputStep input o) init i).1 =
      if i.val = 0 then init.1 else var ⟨base + (i.val - 1) * 3 + 2⟩ := by
  have hl : ∀ (st : Expression F × Expression F) (j : Fin nInputs),
      (inputStep input o st j).localLength = 3 := fun st j => inputStep_localLength input o st j 0
  simp only [Circuit.FoldlM.foldlAcc, hl, inputStep_output]
  exact foldl_fst (fun j => var ⟨base + j * 3 + 2⟩) (fun j => var ⟨base + j * 3 + 1⟩) init

omit [NeZero nInputs] [NeZero mOutputs] in
theorem foldlAcc_outputStep (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs) (base : ℕ)
    (init : Expression F) (j : Fin mOutputs) :
    Circuit.FoldlM.foldlAcc base (Vector.finRange mOutputs) (outputStep input o) init j =
      if j.val = 0 then init else var ⟨base + (j.val - 1) * 3 + 2⟩ := by
  have hl : ∀ (st : Expression F) (j : Fin mOutputs),
      (outputStep input o st j).localLength = 3 := fun st j => outputStep_localLength input o st j 0
  simp only [Circuit.FoldlM.foldlAcc, hl, outputStep_output]
  exact foldl_single (fun j => var ⟨base + j * 3 + 2⟩) init

theorem perLabel_sound (env : Environment F) (input : Var (Inputs nInputs mOutputs) F)
    (iv : Inputs nInputs mOutputs F) (hE : eval env input = iv) (o : Fin mOutputs) (k : ℕ)
    (h : Operations.forAllNoOffset (SC env) (perLabel input o k).2) :
    ((∀ i : Fin nInputs, env.get (k + 1 + i.val * 3 + 1) =
        if iv.inputLabels[i] = iv.outputLabels[o] then 1 else 0) ∧
      PP.Comparators.LessEqThan.Spec 128
        (∑ j : Fin mOutputs, iv.outputValues[j] * (if iv.outputLabels[j] = iv.outputLabels[o] then 1 else 0),
         ∑ i : Fin nInputs, iv.inputValues[i] * (if iv.inputLabels[i] = iv.outputLabels[o] then 1 else 0)) 1) ∧
    Operations.forAllNoOffset (RC env) (perLabel input o k).2 := by
  subst hE
  simp only [SC, perLabel, circuit_norm] at h
  obtain ⟨h0, hIn, h1, hOut, hLE, hOne⟩ := h
  have hIn' := fun i => inputStep_sound env input o _ i _ (hIn i)
  have hOut' := fun j => outputStep_sound env input o _ j _ (hOut j)
  simp only [inputStep_localLength', outputStep_localLength', foldlAcc_inputStep,
    foldlAcc_outputStep, inputStep_output, outputStep_output,
    show 0 < nInputs from Nat.pos_of_neZero _, show 0 < mOutputs from Nat.pos_of_neZero _,
    ↓reduceDIte] at hIn' hOut' h1 hLE hOne
  have hX : Expression.eval env (Fin.foldl mOutputs (fun _ (i : Fin mOutputs) =>
      (var ⟨k + 1 + nInputs * 3 + 1 + i.val * 3 + 2⟩ : Expression F)) (var ⟨k + 1 + nInputs * 3⟩)) =
      ∑ j : Fin mOutputs, (eval env input).outputValues[j] *
        (if (eval env input).outputLabels[j] = (eval env input).outputLabels[o] then 1 else 0) := by
    rw [foldl_single (fun j => var ⟨k + 1 + nInputs * 3 + 1 + j * 3 + 2⟩)]
    exact acc_value env (k + 1 + nInputs * 3 + 1) (var ⟨k + 1 + nInputs * 3⟩) _ h1 (fun j => by
      have e := (hOut' j).1.2
      rw [(hOut' j).1.1] at e
      exact e)
  have hY : Expression.eval env (Fin.foldl nInputs (fun acc (i : Fin nInputs) =>
      ((var ⟨k + 1 + i.val * 3 + 2⟩ : Expression F), acc.2 + var ⟨k + 1 + i.val * 3 + 1⟩))
      ((var ⟨k⟩ : Expression F), (0 : Expression F))).1 =
      ∑ i : Fin nInputs, (eval env input).inputValues[i] *
        (if (eval env input).inputLabels[i] = (eval env input).outputLabels[o] then 1 else 0) := by
    rw [foldl_fst (fun j => var ⟨k + 1 + j * 3 + 2⟩) (fun j => var ⟨k + 1 + j * 3 + 1⟩)]
    exact acc_value env (k + 1) (var ⟨k⟩) _ h0 (fun i => by
      have e := (hIn' i).1.2
      rw [(hIn' i).1.1] at e
      exact e)
  have hLE' := hLE trivial
  rw [hOne, hX, hY] at hLE'
  refine ⟨⟨fun i => (hIn' i).1.1, hLE'⟩, ?_⟩
  simp only [RC, perLabel, circuit_norm, inputStep_localLength', outputStep_localLength',
    foldlAcc_outputStep, show 0 < nInputs from Nat.pos_of_neZero _,
    show 0 < mOutputs from Nat.pos_of_neZero _, ↓reduceDIte]
  exact ⟨fun i => (hIn' i).2, fun j => (hOut' j).2, Or.inr trivial⟩

omit [NeZero nInputs] [NeZero mOutputs] in
theorem perLabel_output_eval (env : Environment F) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (k : ℕ) :
    Expression.eval env (perLabel input o k).1 = ∑ i : Fin nInputs, env.get (k + 1 + i.val * 3 + 1) := by
  simp only [perLabel, circuit_norm, inputStep_output, inputStep_localLength']
  rw [foldl_snd_eval env (fun j => var ⟨k + 1 + j * 3 + 2⟩) (fun j => var ⟨k + 1 + j * 3 + 1⟩)]
  simp [circuit_norm]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumStep_output {k : ℕ} (values : Vector (Expression F) k) (hk : 0 < k)
    (prev : Expression F) (j : Fin (k - 1)) (off : ℕ) :
    (sumStep values hk prev j off).1 = var ⟨off⟩ := by
  simp only [sumStep, circuit_norm]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumStep_localLength' {k : ℕ} (values : Vector (Expression F) k) (hk : 0 < k)
    (prev : Expression F) (j : Fin (k - 1)) (off : ℕ) :
    Operations.localLength (sumStep values hk prev j off).2 = 1 := by
  simp only [sumStep, circuit_norm]

theorem sum_split {k : ℕ} (hk : 0 < k) (v : Vector F k) :
    ∑ i : Fin k, v[i] = v[0] + ∑ i : Fin (k - 1), v[i.val + 1]'(by omega) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  rfl

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumFold_eval (env : Environment F) {k : ℕ} (values : Vector (Expression F) k)
    (vals : Vector F k) (hv : eval env values = vals) (hk : 0 < k) (base : ℕ)
    (h : ∀ i : Fin (k - 1), Operations.forAllNoOffset (SC env)
      (sumStep values hk (Circuit.FoldlM.foldlAcc base (Vector.finRange (k - 1)) (sumStep values hk)
        (values[0]'hk) i) i
        (base + i.val * Operations.localLength (sumStep values hk default i 0).2)).2) :
    Expression.eval env (Fin.foldl (k - 1) (fun acc i => (sumStep values hk acc i
        (base + i.val * Operations.localLength (sumStep values hk default i 0).2)).1) (values[0]'hk)) =
      ∑ i : Fin k, vals[i] := by
  have hval : ∀ (i : ℕ) (hi : i < k), Expression.eval env (values[i]'hi) = vals[i]'hi := by
    intro i hi
    rw [← hv]
    simp [circuit_norm]
  have hl : ∀ (st : Expression F) (j : Fin (k - 1)), (sumStep values hk st j).localLength = 1 :=
    fun st j => sumStep_localLength' values hk st j 0
  have hacc : ∀ i : Fin (k - 1), Circuit.FoldlM.foldlAcc base (Vector.finRange (k - 1))
      (sumStep values hk) (values[0]'hk) i = if i.val = 0 then values[0]'hk else var ⟨base + (i.val - 1)⟩ := by
    intro i
    simp only [Circuit.FoldlM.foldlAcc, hl, sumStep_output, mul_one]
    exact foldl_single (fun j => var ⟨base + j⟩) _
  simp only [sumStep_localLength', sumStep_output, mul_one]
  rw [foldl_single (fun j => var ⟨base + j⟩)]
  have := sum_of_step (fun j => Expression.eval env (if j = 0 then values[0]'hk else var ⟨base + (j - 1)⟩))
    (fun i : Fin (k - 1) => vals[i.val + 1]'(by omega)) (fun i => by
      have e := (sumStep_sound env values hk _ i _ (h i)).1.1
      simp only [hacc, sumStep_localLength', mul_one] at e
      rw [hval] at e
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact e)
  simp only [↓reduceIte, hval] at this
  rw [this, sum_split hk]

theorem p_bound : 2^192 + 2^128 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

theorem val_sum {n : ℕ} (x : Fin n → F) (hx : ∀ i, (x i).val < 2^128) (hn : n < 2^64) :
    (∑ i, x i).val = ∑ i, (x i).val ∧ ∑ i, (x i).val < 2^192 := by
  have hs : ∑ i, (x i).val < 2^192 := by
    calc ∑ i, (x i).val ≤ ∑ _i : Fin n, 2^128 := Finset.sum_le_sum (fun i _ => (hx i).le)
      _ = n * 2^128 := by simp
      _ < 2^64 * 2^128 := Nat.mul_lt_mul_of_pos_right hn (by positivity)
      _ = 2^192 := by norm_num
  refine ⟨?_, hs⟩
  have hc : (∑ i, x i) = ((∑ i, (x i).val : ℕ) : F) := by
    push_cast
    simp [ZMod.natCast_val, ZMod.cast_id]
  rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans hs (lt_of_le_of_lt (Nat.le_add_right _ _) p_bound))]

theorem labelTerm_val (v l c : F) : (v * (if l = c then 1 else 0)).val = if l = c then v.val else 0 := by
  split_ifs <;> simp

theorem labelSum_eq {k : ℕ} (values labels : Vector F k) (l : F)
    (hv : ∀ i : Fin k, values[i].val < 2^128) (hk : k < 2^64) :
    (∑ i : Fin k, values[i] * (if labels[i] = l then 1 else 0)).val = labelSum values labels l ∧
      labelSum values labels l < 2^192 := by
  have := val_sum (fun i : Fin k => values[i] * (if labels[i] = l then 1 else 0)) (fun i => by
    rw [labelTerm_val]; split_ifs
    · exact hv i
    · simp) hk
  simp only [labelTerm_val] at this
  exact this

theorem labelSum_le {n m : ℕ} (vi li : Vector F n) (vo lo : Vector F m) (l : F)
    (hvi : ∀ i : Fin n, vi[i].val < 2^128) (hvo : ∀ j : Fin m, vo[j].val < 2^128)
    (hn : n < 2^64) (hm : m < 2^64)
    (h : PP.Comparators.LessEqThan.Spec 128
      (∑ j : Fin m, vo[j] * (if lo[j] = l then 1 else 0), ∑ i : Fin n, vi[i] * (if li[i] = l then 1 else 0)) 1) :
    labelSum vo lo l ≤ labelSum vi li l := by
  obtain ⟨ho, ho'⟩ := labelSum_eq vo lo l hvo hm
  obtain ⟨hi, hi'⟩ := labelSum_eq vi li l hvi hn
  have hle := PP.Comparators.LessEqThan.spec_le (B := 2^192) h (by rw [ho]; exact ho')
  have : (∑ j : Fin m, vo[j] * (if lo[j] = l then 1 else 0)).val ≤
      (∑ i : Fin n, vi[i] * (if li[i] = l then 1 else 0)).val := hle p_bound
  rw [ho, hi] at this
  exact this

theorem global_eq {n m : ℕ} (vi : Vector F n) (vo : Vector F m) (a : F)
    (hvi : ∀ i : Fin n, vi[i].val < 2^128) (hvo : ∀ j : Fin m, vo[j].val < 2^128) (ha : a.val < 2^128)
    (hn : n < 2^64) (hm : m < 2^64) (h : ∑ i : Fin n, vi[i] = ∑ j : Fin m, vo[j] + a) :
    ∑ i : Fin n, vi[i].val = ∑ j : Fin m, vo[j].val + a.val := by
  obtain ⟨hi, -⟩ := val_sum (fun i : Fin n => vi[i]) hvi hn
  obtain ⟨ho, ho'⟩ := val_sum (fun j : Fin m => vo[j]) hvo hm
  have hadd : (∑ j : Fin m, vo[j] + a).val = (∑ j : Fin m, vo[j]).val + a.val :=
    ZMod.val_add_of_lt (by rw [ho]; exact lt_trans (Nat.add_lt_add ho' ha) p_bound)
  rw [← hi, h, hadd, ho]

theorem perLabel_inherited (env : Environment F) (input : Var (Inputs nInputs mOutputs) F)
    (iv : Inputs nInputs mOutputs F) (hE : eval env input = iv) (o : Fin mOutputs) (k k' : ℕ)
    (h1 : Operations.forAllNoOffset (SC env) (perLabel input o k).2)
    (h2 : Operations.forAllNoOffset (SC env) (inherited (perLabel input o k).1 k').2) :
    ∃ i : Fin nInputs, iv.inputLabels[i] = iv.outputLabels[o] := by
  have hm := (perLabel_sound env input iv hE o k h1).1.1
  have hz := (inherited_sound env _ k' h2).1
  rw [perLabel_output_eval] at hz
  by_contra hne
  simp only [not_exists] at hne
  apply hz
  apply Finset.sum_eq_zero
  intro i _
  rw [hm i]
  simp only [ite_eq_right_iff, one_ne_zero, imp_false]
  exact hne i

/-! ## Completeness helpers -/

/-- A label's surplus is at most `amountOut`: from the global equation and the per-label
inequalities of all output labels. -/
theorem labelSum_surplus {n m : ℕ} (vi li : Vector F n) (vo lo : Vector F m) (a : ℕ)
    (hg : ∑ i : Fin n, vi[i].val = ∑ j : Fin m, vo[j].val + a)
    (hp : ∀ o : Fin m, labelSum vo lo lo[o] ≤ labelSum vi li lo[o]) (o : Fin m) :
    labelSum vi li lo[o] ≤ labelSum vo lo lo[o] + a := by
  set S : Finset F := Finset.univ.image (fun j : Fin m => lo[j]) with hS
  have hL : lo[o] ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ o)
  have hin : ∑ L ∈ S, labelSum vi li L ≤ ∑ i : Fin n, vi[i].val := by
    unfold labelSum
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp
  have hout : ∑ L ∈ S, labelSum vo lo L = ∑ j : Fin m, vo[j].val := by
    unfold labelSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
  have hle : ∑ L ∈ S.erase lo[o], labelSum vo lo L ≤ ∑ L ∈ S.erase lo[o], labelSum vi li L := by
    apply Finset.sum_le_sum
    intro L hL'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hL')
    exact hp j
  rw [← Finset.add_sum_erase S (labelSum vi li) hL] at hin
  rw [← Finset.add_sum_erase S (labelSum vo lo) hL] at hout
  omega

/-- No wrap in the `LessEqThan(128)` difference when `x ≤ y < x + 2^128`. -/
theorem diff_lt {x y : F} {B : ℕ} (hxy : x.val ≤ y.val) (hyx : y.val < x.val + 2^128)
    (hy : y.val < B) (hB : B + 2^128 < BN254_PRIME) :
    (x + (2^128 : F) - (y + 1)).val < 2^128 := by
  have hk : ((x.val + 2^128 - (y.val + 1) : ℕ) : F) = x + (2^128 : F) - (y + 1) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    norm_num
  rw [← hk, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- The condition `circuit_proof_start` puts on the operations in a completeness goal. -/
abbrev CC (env : ProverEnvironment F) : ConditionNoOffset F :=
  { assert := fun e => Expression.eval env.toEnvironment e = 0,
    lookup := fun l => l.Completeness env.toEnvironment,
    interact := fun i => i.Guarantees env.toEnvironment,
    subcircuit := fun {_m} s => s.ProverAssumptions env }

theorem rangeCheck_complete (env : ProverEnvironment F) (v : Expression F) (k : ℕ)
    (hv : (v.eval env.toEnvironment).val < 2^128) :
    Operations.forAllNoOffset (CC env) (rangeCheck v k).2 := by
  simp only [CC, rangeCheck, circuit_norm]
  exact hv

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumStep_complete (env : ProverEnvironment F) {k : ℕ} (values : Vector (Expression F) k)
    (hk : 0 < k) (prev : Expression F) (j : Fin (k - 1)) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (sumStep values hk prev j off).2) :
    Operations.forAllNoOffset (SC env.toEnvironment) (sumStep values hk prev j off).2 ∧
    Operations.forAllNoOffset (CC env) (sumStep values hk prev j off).2 := by
  simp only [SC, CC, sumStep, circuit_norm] at h ⊢
  exact h

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inputStep_complete (env : ProverEnvironment F) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (st : Expression F × Expression F) (i : Fin nInputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inputStep input o st i off).2) :
    Operations.forAllNoOffset (SC env.toEnvironment) (inputStep input o st i off).2 ∧
    Operations.forAllNoOffset (CC env) (inputStep input o st i off).2 := by
  simp only [SC, CC, inputStep, circuit_norm, Circomlib.IsEqual.circuit] at h ⊢
  exact ⟨h, h.2⟩

omit [NeZero nInputs] [NeZero mOutputs] in
theorem outputStep_complete (env : ProverEnvironment F) (input : Var (Inputs nInputs mOutputs) F)
    (o : Fin mOutputs) (st : Expression F) (j : Fin mOutputs) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (outputStep input o st j off).2) :
    Operations.forAllNoOffset (SC env.toEnvironment) (outputStep input o st j off).2 ∧
    Operations.forAllNoOffset (CC env) (outputStep input o st j off).2 := by
  simp only [SC, CC, outputStep, circuit_norm, Circomlib.IsEqual.circuit] at h ⊢
  exact ⟨h, h.2⟩

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inherited_complete (env : ProverEnvironment F) (e : Expression F) (off : ℕ)
    (h : env.UsesLocalWitnessesCompleteness off (inherited e off).2)
    (he : e.eval env.toEnvironment ≠ 0) :
    Operations.forAllNoOffset (CC env) (inherited e off).2 := by
  simp only [CC, inherited, circuit_norm, Circomlib.IsZero.circuit] at h ⊢
  rw [h, ite_eq_right he]

theorem perLabel_complete (env : ProverEnvironment F) (input : Var (Inputs nInputs mOutputs) F)
    (iv : Inputs nInputs mOutputs F) (hE : eval env.toEnvironment input = iv) (o : Fin mOutputs)
    (k : ℕ) (hsize : nInputs + mOutputs < 2^64) (hA : Spec iv)
    (h : env.UsesLocalWitnessesCompleteness k (perLabel input o k).2) :
    (∀ i : Fin nInputs, env.get (k + 1 + i.val * 3 + 1) =
        if iv.inputLabels[i] = iv.outputLabels[o] then 1 else 0) ∧
    Operations.forAllNoOffset (CC env) (perLabel input o k).2 := by
  subst hE
  simp only [perLabel, circuit_norm] at h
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
  obtain ⟨hRin, hRout, hRamt, hG, hP, -⟩ := hA
  have hn : nInputs < 2^64 := lt_of_le_of_lt (Nat.le_add_right _ _) hsize
  have hm : mOutputs < 2^64 := lt_of_le_of_lt (Nat.le_add_left _ _) hsize
  obtain ⟨hxv, -⟩ := labelSum_eq (eval env.toEnvironment input).outputValues
    (eval env.toEnvironment input).outputLabels (eval env.toEnvironment input).outputLabels[o] hRout hm
  obtain ⟨hyv, hyb⟩ := labelSum_eq (eval env.toEnvironment input).inputValues
    (eval env.toEnvironment input).inputLabels (eval env.toEnvironment input).outputLabels[o] hRin hn
  have hsur := labelSum_surplus _ _ _ _ _ hG hP o
  set X := ∑ j : Fin mOutputs, (eval env.toEnvironment input).outputValues[j] *
        (if (eval env.toEnvironment input).outputLabels[j] =
          (eval env.toEnvironment input).outputLabels[o] then 1 else 0) with hXdef
  set Y := ∑ i : Fin nInputs, (eval env.toEnvironment input).inputValues[i] *
        (if (eval env.toEnvironment input).inputLabels[i] =
          (eval env.toEnvironment input).outputLabels[o] then 1 else 0) with hYdef
  have hlt : (X + (2^128 : F) - (Y + 1)).val < 2^128 := diff_lt (B := 2^192)
    (by rw [hxv, hyv]; exact hP o) (by rw [hxv, hyv]; omega) (by rw [hyv]; exact hyb) p_bound
  have hPA := lt_trans hlt (show (2:ℕ)^128 < 2^(128+1) by norm_num)
  obtain ⟨-, hout⟩ := (hLE hPA).1 trivial
  simp only [CC, perLabel, circuit_norm]
  simp only [inputStep_localLength', outputStep_localLength',
    foldlAcc_outputStep, inputStep_output, outputStep_output,
    show 0 < nInputs from Nat.pos_of_neZero _, show 0 < mOutputs from Nat.pos_of_neZero _,
    ↓reduceDIte]
  rw [hX, hY, hout]
  refine ⟨fun i => ?_, h0, fun i => (hIn' i).2, h1, fun j => (hOut' j).2, hPA, ite_eq_left hlt⟩
  have e := (hIn'' i).1.1
  simp only [circuit_norm] at e ⊢
  exact e

theorem natCast_ne_zero_of_lt {c : ℕ} (h1 : 0 < c) (h2 : c < 2^64) : ((c : ℕ) : F) ≠ 0 := by
  intro h0
  have := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt (lt_trans h2 (by unfold BN254_PRIME BN254.scalarFieldSize; norm_num)),
    ZMod.val_zero] at this
  omega

/-- Hypothesis `hsize`: the sums cannot wrap in the field. A condition on the parameters only
(1..5 when deployed). -/
theorem soundness (hsize : nInputs + mOutputs < 2^64) :
    GeneralFormalCircuit.Soundness F (Input := Inputs nInputs mOutputs) (Output := unit) main
      (fun _ _ => True) (fun input _ _ => Spec input) := by
  circuit_proof_start
  obtain ⟨hRin, hRout, hRamt, hSin, hSout, hTot, hEq, hPer, hInh⟩ := h_holds
  obtain ⟨hIV, hIL, hOV, hOL, hAmt⟩ := h_input
  have hE : eval env (⟨input_var_inputValues, input_var_inputLabels, input_var_outputValues,
      input_var_outputLabels, input_var_amountOut⟩ : Inputs nInputs mOutputs (Expression F)) =
      (⟨input_inputValues, input_inputLabels, input_outputValues, input_outputLabels,
        input_amountOut⟩ : Inputs nInputs mOutputs F) := by
    simp only [circuit_norm, hIV, hIL, hOV, hOL, hAmt]
  have hval : ∀ {k : ℕ} (vs : Vector (Expression F) k) (ws : Vector F k), eval env vs = ws →
      ∀ i : Fin k, Expression.eval env vs[i] = ws[i] := by
    intro k vs ws h i
    rw [← h]
    simp [circuit_norm]
  have riv : ∀ i : Fin nInputs, input_inputValues[i].val < 2^128 := fun i => by
    rw [← hval _ _ hIV i]; exact (rangeCheck_sound env _ _ (hRin i)).1
  have rov : ∀ j : Fin mOutputs, input_outputValues[j].val < 2^128 := fun j => by
    rw [← hval _ _ hOV j]; exact (rangeCheck_sound env _ _ (hRout j)).1
  have ramt : input_amountOut.val < 2^128 := by
    rw [← hAmt]; exact (rangeCheck_sound env _ _ hRamt).1
  have hn : nInputs < 2^64 := lt_of_le_of_lt (Nat.le_add_right _ _) hsize
  have hm : mOutputs < 2^64 := lt_of_le_of_lt (Nat.le_add_left _ _) hsize
  have sIn := sumFold_eval env _ _ hIV _ _ hSin
  have sOut := sumFold_eval env _ _ hOV _ _ hSout
  refine ⟨⟨riv, rov, ramt, ?_, fun o => ?_, fun o => ?_⟩,
    fun i => (rangeCheck_sound env _ _ (hRin i)).2, fun j => (rangeCheck_sound env _ _ (hRout j)).2,
    (rangeCheck_sound env _ _ hRamt).2, fun i => (sumStep_sound env _ _ _ _ _ (hSin i)).2,
    fun i => (sumStep_sound env _ _ _ _ _ (hSout i)).2,
    fun o => (perLabel_sound env _ _ hE o _ (hPer o)).2, fun o => (inherited_sound env _ _ (hInh o)).2⟩
  · apply global_eq _ _ _ riv rov ramt hn hm
    exact sIn.symm.trans (hEq.trans (hTot.trans (congrArg (· + input_amountOut) sOut)))
  · exact labelSum_le _ _ _ _ _ riv rov hn hm (perLabel_sound env _ _ hE o _ (hPer o)).1.2
  · exact perLabel_inherited env _ _ hE o _ _ (hPer o) (hInh o)

theorem completeness (hsize : nInputs + mOutputs < 2^64) :
    GeneralFormalCircuit.Completeness F (Input := Inputs nInputs mOutputs) (Output := unit) main
      (fun input _ _ => ProverAssumptions input) (fun _ _ _ => True) := by
  circuit_proof_start
  obtain ⟨eRin, eRout, eRamt, eSin, eSout, eTot, ePer, eInh⟩ := h_env
  obtain ⟨hIV, hIL, hOV, hOL, hAmt⟩ := h_input
  have hE : eval env.toEnvironment (⟨input_var_inputValues, input_var_inputLabels,
      input_var_outputValues, input_var_outputLabels, input_var_amountOut⟩ :
        Inputs nInputs mOutputs (Expression F)) =
      (⟨input_inputValues, input_inputLabels, input_outputValues, input_outputLabels,
        input_amountOut⟩ : Inputs nInputs mOutputs F) := by
    simp only [circuit_norm, hIV, hIL, hOV, hOL, hAmt]
  have hval : ∀ {k : ℕ} (vs : Vector (Expression F) k) (ws : Vector F k),
      eval env.toEnvironment vs = ws → ∀ i : Fin k, Expression.eval env.toEnvironment vs[i] = ws[i] := by
    intro k vs ws h i
    rw [← h]
    simp [circuit_norm]
  have hA := h_assumptions
  dsimp only [ProverAssumptions, Spec] at hA
  obtain ⟨hRin, hRout, hRamt, hG, -, hI⟩ := hA
  have hn : nInputs < 2^64 := lt_of_le_of_lt (Nat.le_add_right _ _) hsize
  have sIn' := fun i => sumStep_complete env _ _ _ _ _ (eSin i)
  have sOut' := fun i => sumStep_complete env _ _ _ _ _ (eSout i)
  have sIn := sumFold_eval env.toEnvironment _ _ hIV _ _ (fun i => (sIn' i).1)
  have sOut := sumFold_eval env.toEnvironment _ _ hOV _ _ (fun i => (sOut' i).1)
  have pl := fun o => perLabel_complete env _ _ hE o _ hsize h_assumptions (ePer o)
  have hF : ∑ i : Fin nInputs, input_inputValues[i] =
      ∑ j : Fin mOutputs, input_outputValues[j] + input_amountOut := by
    have := congrArg (Nat.cast : ℕ → F) hG
    push_cast [ZMod.natCast_zmod_val] at this
    exact this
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
    rw [perLabel_output_eval, Finset.sum_congr rfl (fun i _ => (pl o).1 i), Finset.sum_boole]
    obtain ⟨i, hi⟩ := hI o
    refine natCast_ne_zero_of_lt (Finset.card_pos.mpr ⟨i, ?_⟩)
      (lt_of_le_of_lt (Finset.card_filter_le _ _) ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    · rw [Finset.card_univ, Fintype.card_fin]
      exact hn

/-! ## Computable witnesses -/

/-- The condition of `FormalCircuitBase.ComputableWitnesses`, with the input hypothesis `P`. -/
abbrev CW (env env' : ProverEnvironment F) (P : Prop) : Condition F :=
  { witness := fun n _ compute => P → env.AgreesBelow n env' → compute.eval env = compute.eval env',
    subcircuit := fun n _ s => P → s.ComputableWitnesses n env env' }

theorem rangeCheck_computable (env env' : ProverEnvironment F) (P : Prop) (v : Expression F)
    (k : ℕ) (h : P → env.AgreesBelow k env' →
      v.eval env.toEnvironment = v.eval env'.toEnvironment) :
    Operations.forAll k (CW env env' P) (rangeCheck v k).2 := by
  simp only [CW, circuit_norm, rangeCheck, Circomlib.Num2Bits.circuit]
  intro hP
  apply GeneralFormalCircuit.toSubcircuit_computableWitnesses _ rfl
  intro hA
  simp only [circuit_norm]
  exact h hP hA

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumStep_computable (env env' : ProverEnvironment F) (P : Prop) {k : ℕ}
    (values : Vector (Expression F) k) (hk : 0 < k) (prev : Expression F) (j : Fin (k - 1))
    (off : ℕ) (h : P → env.AgreesBelow off env' →
      prev.eval env.toEnvironment = prev.eval env'.toEnvironment ∧
      (values[j.val + 1]'(by omega)).eval env.toEnvironment =
        (values[j.val + 1]'(by omega)).eval env'.toEnvironment) :
    Operations.forAll off (CW env env' P) (sumStep values hk prev j off).2 := by
  simp only [CW, circuit_norm, sumStep]
  refine ⟨fun hP hA => ?_, fun _ => ?_⟩
  · obtain ⟨h1, h2⟩ := h hP hA
    simp only [circuit_norm] at h2
    rw [h1, h2]
  · simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit,
      Gadgets.Equality.main]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inputStep_computable (env env' : ProverEnvironment F) (P : Prop)
    (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs) (st : Expression F × Expression F)
    (i : Fin nInputs) (off : ℕ) (h : P → env.AgreesBelow off env' →
      st.1.eval env.toEnvironment = st.1.eval env'.toEnvironment ∧
      input.inputValues[i].eval env.toEnvironment = input.inputValues[i].eval env'.toEnvironment ∧
      input.inputLabels[i].eval env.toEnvironment = input.inputLabels[i].eval env'.toEnvironment ∧
      input.outputLabels[o].eval env.toEnvironment = input.outputLabels[o].eval env'.toEnvironment) :
    Operations.forAll off (CW env env' P) (inputStep input o st i off).2 := by
  simp only [CW, circuit_norm, inputStep, Circomlib.IsEqual.circuit]
  refine ⟨fun hP => ?_, fun hP hA => ?_, fun _ => ?_⟩
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    obtain ⟨-, -, h3, h4⟩ := h hP hA
    simp only [circuit_norm] at h3 h4 ⊢
    simp only [h3, h4]
  · obtain ⟨h1, h2, -, -⟩ := h hP (hA.of_le (by omega))
    simp only [circuit_norm] at h2
    rw [h1, h2, hA.get_eq (by omega)]
  · simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit,
      Gadgets.Equality.main]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem outputStep_computable (env env' : ProverEnvironment F) (P : Prop)
    (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs) (st : Expression F)
    (j : Fin mOutputs) (off : ℕ) (h : P → env.AgreesBelow off env' →
      st.eval env.toEnvironment = st.eval env'.toEnvironment ∧
      input.outputValues[j].eval env.toEnvironment = input.outputValues[j].eval env'.toEnvironment ∧
      input.outputLabels[j].eval env.toEnvironment = input.outputLabels[j].eval env'.toEnvironment ∧
      input.outputLabels[o].eval env.toEnvironment = input.outputLabels[o].eval env'.toEnvironment) :
    Operations.forAll off (CW env env' P) (outputStep input o st j off).2 := by
  simp only [CW, circuit_norm, outputStep, Circomlib.IsEqual.circuit]
  refine ⟨fun hP => ?_, fun hP hA => ?_, fun _ => ?_⟩
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    obtain ⟨-, -, h3, h4⟩ := h hP hA
    simp only [circuit_norm] at h3 h4 ⊢
    simp only [h3, h4]
  · obtain ⟨h1, h2, -, -⟩ := h hP (hA.of_le (by omega))
    simp only [circuit_norm] at h2
    rw [h1, h2, hA.get_eq (by omega)]
  · simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit,
      Gadgets.Equality.main]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem inherited_computable (env env' : ProverEnvironment F) (P : Prop) (e : Expression F)
    (off : ℕ) (h : P → env.AgreesBelow off env' →
      e.eval env.toEnvironment = e.eval env'.toEnvironment) :
    Operations.forAll off (CW env env' P) (inherited e off).2 := by
  simp only [CW, circuit_norm, inherited, Circomlib.IsZero.circuit]
  refine ⟨fun hP => ?_, fun _ => ?_⟩
  · apply FormalCircuit.toSubcircuit_computableWitnesses _ rfl
    intro hA
    simp only [circuit_norm]
    exact h hP hA
  · simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit,
      Gadgets.Equality.main]

theorem eq_cw (env env' : ProverEnvironment F) (m n : ℕ) (a b : Expression F) (h : m = n) :
    (@FormalAssertion.toSubcircuit F _ (ProvablePair field field) ProvablePair.instance
      (Gadgets.Equality.circuit field) m (a, b)).ComputableWitnesses n env env' := by
  subst h
  simp only [circuit_norm, Subcircuit.ComputableWitnesses, FormalAssertion.toSubcircuit,
      Operations.forAll_toFlat_iff, Operations.forAllFlat, Gadgets.Equality.circuit,
      Gadgets.Equality.main]

theorem perLabel_computable (env env' : ProverEnvironment F) (P : Prop)
    (input : Var (Inputs nInputs mOutputs) F) (o : Fin mOutputs) (k : ℕ)
    (hI : P → ∀ i : Fin nInputs,
      input.inputValues[i].eval env.toEnvironment = input.inputValues[i].eval env'.toEnvironment ∧
      input.inputLabels[i].eval env.toEnvironment = input.inputLabels[i].eval env'.toEnvironment)
    (hO : P → ∀ j : Fin mOutputs,
      input.outputValues[j].eval env.toEnvironment = input.outputValues[j].eval env'.toEnvironment ∧
      input.outputLabels[j].eval env.toEnvironment = input.outputLabels[j].eval env'.toEnvironment) :
    Operations.forAll k (CW env env' P) (perLabel input o k).2 := by
  simp only [CW, circuit_norm, perLabel]
  simp only [inputStep_localLength', outputStep_localLength', foldlAcc_outputStep, inputStep_output, outputStep_output,
    show 0 < nInputs from Nat.pos_of_neZero _, show 0 < mOutputs from Nat.pos_of_neZero _,
    ↓reduceDIte]
  have hn0 : nInputs ≠ 0 := NeZero.ne _
  have hm0 : mOutputs ≠ 0 := NeZero.ne _
  refine ⟨fun _ => ?_, fun i => ?_, fun _ => ?_, fun j => ?_, fun hP => ?_, fun _ => ?_⟩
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
  · refine GeneralFormalCircuit.toSubcircuit_computableWitnesses _ ?_ (fun hA => ?_)
    · simp only [Circuit.foldlRange.localLength_eq, inputStep_localLength, outputStep_localLength,
        circuit_norm]
      try split_ifs
      all_goals omega
    · rw [foldl_single (fun j => var ⟨k + 1 + nInputs * 3 + 1 + j * 3 + 2⟩),
        foldl_fst (fun j => var ⟨k + 1 + j * 3 + 2⟩) (fun j => var ⟨k + 1 + j * 3 + 1⟩)]
      simp only [hn0, hm0, ↓reduceIte, circuit_norm, Prod.mk.injEq]
      exact ⟨hA.get_eq (by omega), hA.get_eq (by omega)⟩
  · exact eq_cw env env' _ _ _ _ (by
      simp only [Circuit.foldlRange.localLength_eq, inputStep_localLength, outputStep_localLength,
        circuit_norm, PP.Comparators.LessEqThan.circuit, PP.Comparators.LessThan.circuit]
      try split_ifs
      all_goals omega)

theorem requirementsChannelsLawful (input : Var (Inputs nInputs mOutputs) F) (offset : ℕ) :
    ((main input).operations offset).RequirementsChannelsLawful
      (elaborated (nInputs := nInputs) (mOutputs := mOutputs)).channelsWithGuarantees [] := by
  have hI : (Circomlib.IsEqual.circuit (p := BN254_PRIME)).channelsWithRequirements = [] := rfl
  simp only [circuit_norm, seval, main]
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  simp [hI]

omit [NeZero nInputs] [NeZero mOutputs] in
theorem foldlAcc_sumStep {k : ℕ} (values : Vector (Expression F) k) (hk : 0 < k) (base : ℕ)
    (i : Fin (k - 1)) :
    Circuit.FoldlM.foldlAcc base (Vector.finRange (k - 1)) (sumStep values hk) (values[0]'hk) i =
      if i.val = 0 then values[0]'hk else var ⟨base + (i.val - 1)⟩ := by
  have hl : ∀ (st : Expression F) (j : Fin (k - 1)), (sumStep values hk st j).localLength = 1 :=
    fun st j => sumStep_localLength' values hk st j 0
  simp only [Circuit.FoldlM.foldlAcc, hl, sumStep_output, mul_one]
  exact foldl_single (fun j => var ⟨base + j⟩) _

omit [NeZero nInputs] [NeZero mOutputs] in
theorem sumFold_computable (env env' : ProverEnvironment F) {k : ℕ}
    (values : Vector (Expression F) k) (hk : 0 < k) (base : ℕ)
    (hv : ∀ i : Fin k, Expression.eval env.toEnvironment values[i] =
      Expression.eval env'.toEnvironment values[i])
    (hA : env.AgreesBelow (base + (k - 1)) env') :
    Expression.eval env.toEnvironment (Fin.foldl (k - 1) (fun acc i => (sumStep values hk acc i
        (base + i.val * Operations.localLength (sumStep values hk default i 0).2)).1) (values[0]'hk)) =
    Expression.eval env'.toEnvironment (Fin.foldl (k - 1) (fun acc i => (sumStep values hk acc i
        (base + i.val * Operations.localLength (sumStep values hk default i 0).2)).1) (values[0]'hk)) := by
  simp only [sumStep_localLength', sumStep_output, mul_one]
  rw [foldl_single (fun j => var ⟨base + j⟩)]
  split_ifs
  · exact hv ⟨0, hk⟩
  · simp only [circuit_norm]
    exact hA.get_eq (by omega)

theorem computableWitnesses :
    FormalCircuitBase.ComputableWitnesses (F := F) (Input := Inputs nInputs mOutputs) (Output := unit)
      main := by
  rintro n ⟨iv, il, ov, ol, amt⟩ env env'
  simp only [circuit_norm, main]
  have vecEq : ∀ {k : ℕ} (vs : Vector (Expression F) k),
      eval env.toEnvironment vs = eval env'.toEnvironment vs →
      ∀ i : Fin k, Expression.eval env.toEnvironment vs[i] = Expression.eval env'.toEnvironment vs[i] := by
    intro k vs h i
    have := congrArg (·[i.val]) h
    simp only [circuit_norm] at this ⊢
    exact this
  refine ⟨⟨fun i => ?_, fun j => ?_, ?_, fun i => ?_, fun j => ?_, fun hP hA => ?_, fun _ => ?_,
    fun _ => ?_, fun o => ?_, fun o => ?_⟩, ?_⟩
  · exact rangeCheck_computable env env' _ _ _ (fun hP _ => vecEq iv hP.1 i)
  · exact rangeCheck_computable env env' _ _ _ (fun hP _ => vecEq ov hP.2.2.1 j)
  · exact rangeCheck_computable env env' _ _ _ (fun hP _ => hP.2.2.2.2)
  · apply sumStep_computable
    intro hP hA
    simp only [sumStep_localLength', mul_one] at hA
    refine ⟨?_, vecEq iv hP.1 ⟨i.val + 1, by omega⟩⟩
    rw [foldlAcc_sumStep]
    by_cases hj : i.val = 0
    · rw [ite_eq_left hj]
      exact vecEq iv hP.1 ⟨0, Nat.pos_of_neZero _⟩
    · rw [ite_eq_right hj]
      simp only [circuit_norm]
      exact hA.get_eq (by omega)
  · apply sumStep_computable
    intro hP hA
    simp only [sumStep_localLength', mul_one] at hA
    refine ⟨?_, vecEq ov hP.2.2.1 ⟨j.val + 1, by omega⟩⟩
    rw [foldlAcc_sumStep]
    by_cases hj : j.val = 0
    · rw [ite_eq_left hj]
      exact vecEq ov hP.2.2.1 ⟨0, Nat.pos_of_neZero _⟩
    · rw [ite_eq_right hj]
      simp only [circuit_norm]
      exact hA.get_eq (by simp only [sumStep_localLength', mul_one]; omega)
  · rw [sumFold_computable env env' ov _ _ (vecEq ov hP.2.2.1) (hA.of_le ?_), hP.2.2.2.2]
    simp only [sumStep_localLength']
    split_ifs <;> omega
  · exact eq_cw env env' _ _ _ _ (by simp only [circuit_norm])
  · exact eq_cw env env' _ _ _ _ (by simp only [circuit_norm])
  · apply perLabel_computable
    · exact fun hP i => ⟨vecEq iv hP.1 i, vecEq il hP.2.1 i⟩
    · exact fun hP j => ⟨vecEq ov hP.2.2.1 j, vecEq ol hP.2.2.2.1 j⟩
  · apply inherited_computable
    intro hP hA
    rw [perLabel_output_eval, perLabel_output_eval]
    apply Finset.sum_congr rfl
    intro i _
    have hoL : o.val * (1 + 3 * nInputs + 1 + 3 * mOutputs + 130) + (1 + 3 * nInputs + 1 + 3 * mOutputs + 130)
        ≤ mOutputs * (1 + 3 * nInputs + 1 + 3 * mOutputs + 130) := by
      have := Nat.mul_le_mul_right (1 + 3 * nInputs + 1 + 3 * mOutputs + 130) (Nat.succ_le_of_lt o.isLt)
      rw [Nat.succ_mul] at this
      exact this
    exact hA.get_eq (by simp only [perLabel_localLength]; omega)
  · exact fun _ _ => rfl

def circuit (hsize : nInputs + mOutputs < 2^64) :
    GeneralFormalCircuit F (Inputs nInputs mOutputs) unit where
  main := main
  elaborated := elaborated
  Spec input _ _ := Spec input
  ProverAssumptions input _ _ := ProverAssumptions input
  soundness := soundness hsize
  completeness := completeness hsize
  requirementsChannelsLawful := requirementsChannelsLawful
  computableWitnesses := computableWitnesses

end PP.ValueConservation
