import Clean.Circomlib.Bitify
import Clean.Circomlib.Comparators

/-!
# circomlib `LessThan(n)` and `LessEqThan(n)` with an assumption-free description

The constraints are those of circomlib 2.0.5 `comparators.circom`, and `main` is literally CLean's
`Circomlib.LessThan.main` (`Clean/Circomlib/Comparators.lean`), so the flattened constraints are
the same as with `Circomlib.LessEqThan.circuit`. What differs is only the description.

CLean's `LessEqThan.circuit n` assumes both inputs are below `2^n` and promises nothing otherwise.
`ValueConservation` compares per-label SUMS of up to `nInputs` (or `mOutputs`) values below
`2^128` with `LessEqThan(128)`, so CLean's assumption cannot be discharged there. Here the
description is what the constraints say for every input: `Num2Bits(n+1)` of
`d = in[0] + 2^n - in[1]` forces `d.val < 2^(n+1)`, and `out = 1 - bit n` is 1 exactly when
`d.val < 2^n`. Why this needs no assumption: `docs/mirror-map.md`, "Comparators".

```
template LessThan(n) {
    assert(n <= 252);
    signal input in[2];
    signal output out;

    component n2b = Num2Bits(n+1);

    n2b.in <== in[0]+ (1 << n) - in[1];

    out <== 1-n2b.out[n];
}

template LessEqThan(n) {
    signal input in[2];
    signal output out;

    component lt = LessThan(n);

    lt.in[0] <== in[0];
    lt.in[1] <== in[1]+1;
    lt.out ==> out;
}
```
-/

namespace PP.Comparators

variable {p : ℕ} [Fact p.Prime] [Fact (p > 2)]

namespace LessThan

/-- Bit `n` of a number below `2^(n+1)` is set exactly when the number is at least `2^n`. -/
theorem testBit_eq_of_lt_two_pow_succ {n d : ℕ} (hd : d < 2 ^ (n + 1)) :
    d.testBit n = !decide (d < 2 ^ n) := by
  by_cases h : d < 2 ^ n
  · rw [Nat.testBit_eq_false_of_lt h, decide_eq_true h]; rfl
  · have h' : d - 2 ^ n < 2 ^ n := by rw [pow_succ] at hd; omega
    have : d = 2 ^ n + (d - 2 ^ n) := by omega
    rw [this, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt h']
    simp

def Spec (n : ℕ) (input : F p × F p) (output : F p) : Prop :=
  (input.1 + (2^n : F p) - input.2).val < 2^(n+1) ∧
  output = if (input.1 + (2^n : F p) - input.2).val < 2^n then 1 else 0

def ProverAssumptions (n : ℕ) (input : F p × F p) : Prop :=
  (input.1 + (2^n : F p) - input.2).val < 2^(n+1)

def circuit (n : ℕ) (hn : 2^(n+1) < p) : GeneralFormalCircuit (F p) fieldPair field where
  main := Circomlib.LessThan.main n hn
  Spec input output _ := Spec n input output
  ProverAssumptions input _ _ := ProverAssumptions n input
  soundness := by
    circuit_proof_start [Circomlib.LessThan.main, Circomlib.Num2Bits.circuit]
    subst h_input
    obtain ⟨⟨hlt, hbits⟩, hout⟩ := h_holds
    refine ⟨hlt, ?_⟩
    have h := congrArg (fun v => v[n]) hbits
    simp only [Vector.getElem_mapRange, Utils.Bits.fieldToBits, Utils.Bits.toBits,
      Vector.getElem_map] at h
    rw [hout, h, testBit_eq_of_lt_two_pow_succ hlt]
    by_cases hd : (Expression.eval env input_var.1 + 2 ^ n - Expression.eval env input_var.2).val < 2 ^ n
      <;> simp [hd]
  completeness := by
    circuit_proof_start [Circomlib.LessThan.main, Circomlib.Num2Bits.circuit]
    subst h_input
    exact ⟨h_assumptions, h_env.2⟩

end LessThan

namespace LessEqThan

def Spec (n : ℕ) (input : F p × F p) (output : F p) : Prop :=
  LessThan.Spec n (input.1, input.2 + 1) output

def ProverAssumptions (n : ℕ) (input : F p × F p) : Prop :=
  LessThan.ProverAssumptions n (input.1, input.2 + 1)

def circuit (n : ℕ) (hn : 2^(n+1) < p) : GeneralFormalCircuit (F p) fieldPair field where
  main := fun (x, y) => LessThan.circuit n hn (x, y + 1)
  Spec input output _ := Spec n input output
  ProverAssumptions input _ _ := ProverAssumptions n input
  soundness := by
    circuit_proof_start [LessThan.circuit]
    subst h_input
    exact h_holds
  completeness := by
    circuit_proof_start [LessThan.circuit]
    subst h_input
    exact h_assumptions

omit [Fact (p > 2)] in
/-- Integer meaning of output 1: if `x.val < B` and `B + 2^n < p` (no wrap-around), output 1
means `x.val ≤ y.val`. No bound on `y` is needed. -/
theorem spec_le {n B : ℕ} {x y : F p} (h : Spec n (x, y) 1) (hx : x.val < B)
    (hB : B + 2 ^ n < p) : x.val ≤ y.val := by
  by_contra hxy
  rw [not_le] at hxy
  obtain ⟨-, h1⟩ := h
  have hd : (x + (2 ^ n : F p) - (y + 1)).val < 2 ^ n := by
    by_contra hd
    simp [hd] at h1
  have hk : ((x.val - (y.val + 1) + 2 ^ n : ℕ) : F p) = x + (2 ^ n : F p) - (y + 1) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [← hk, ZMod.val_natCast_of_lt (by omega)] at hd
  omega

end LessEqThan

end PP.Comparators
