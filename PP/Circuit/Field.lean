import Clean.Circomlib.Poseidon

/-!
# Facts about the BN254 scalar field shared by every copy

CLean's Num2Bits, comparators and Mux1 need `Fact (p > 2)`, which CLean does not provide for
`BN254_PRIME`. The `2^n < p` lemmas are the side conditions
CLean's `Num2Bits.circuit n` and `LessEqThan.circuit n` take as arguments; Circom has none.
-/

namespace PP

open Specs.Poseidon (BN254_PRIME)

instance : Fact (BN254_PRIME > 2) := ⟨by unfold BN254_PRIME BN254.scalarFieldSize; norm_num⟩

theorem two_pow_128_lt : 2^128 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

theorem two_pow_160_lt : 2^160 < BN254_PRIME := by
  unfold BN254_PRIME BN254.scalarFieldSize; norm_num

end PP
