import PP.Circuit.Deposit
import PP.Circuit.Ragequit
import PP.Circuit.TransactSoundness

/-!
# The outputs are determined by the inputs

For each deployed template: two witness assignments that satisfy every constraint and agree on
the input values give the same output values, so no output is under-constrained. Each follows
from the soundness theorem, whose `Spec` gives every output as a function of the inputs.
Transact is covered for every `nInputs`, `mOutputs` and depths at once.
-/

namespace PP

open Specs.Poseidon (F BN254_PRIME)

theorem Deposit.outputs_determined (offset : ℕ) (env₁ env₂ : Environment F)
    (input_var : Var Deposit.Inputs F) (input : Deposit.Inputs F)
    (h₁ : eval env₁ input_var = input) (h₂ : eval env₂ input_var = input)
    (hc₁ : ConstraintsHold.Soundness env₁ (Deposit.main input_var |>.operations offset))
    (hc₂ : ConstraintsHold.Soundness env₂ (Deposit.main input_var |>.operations offset)) :
    eval env₁ (ElaboratedCircuit.output Deposit.main input_var offset) =
      eval env₂ (ElaboratedCircuit.output Deposit.main input_var offset) := by
  obtain ⟨⟨-, -, hc₁⟩, -⟩ := Deposit.soundness offset env₁ input_var input h₁ trivial hc₁
  obtain ⟨⟨-, -, hc₂⟩, -⟩ := Deposit.soundness offset env₂ input_var input h₂ trivial hc₂
  exact hc₁.trans hc₂.symm

theorem Ragequit.outputs_determined (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME)
    (hmax : maxDepth < 2^6) (offset : ℕ) (env₁ env₂ : Environment F)
    (input_var : Var (Ragequit.Inputs maxDepth) F) (input : Ragequit.Inputs maxDepth F)
    (h₁ : eval env₁ input_var = input) (h₂ : eval env₂ input_var = input)
    (hc₁ : ConstraintsHold.Soundness env₁ (Ragequit.main maxDepth hn input_var |>.operations offset))
    (hc₂ : ConstraintsHold.Soundness env₂ (Ragequit.main maxDepth hn input_var |>.operations offset)) :
    eval env₁ (ElaboratedCircuit.output (Ragequit.main maxDepth hn) input_var offset) =
      eval env₂ (ElaboratedCircuit.output (Ragequit.main maxDepth hn) input_var offset) := by
  obtain ⟨hs₁, -⟩ := Ragequit.soundness maxDepth hn hmax offset env₁ input_var input h₁ trivial hc₁
  obtain ⟨hs₂, -⟩ := Ragequit.soundness maxDepth hn hmax offset env₂ input_var input h₂ trivial hc₂
  obtain ⟨-, -, -, -, hc₁, hn₁⟩ := hs₁
  obtain ⟨-, -, -, -, hc₂, hn₂⟩ := hs₂
  generalize eval env₁ (ElaboratedCircuit.output (Ragequit.main maxDepth hn) input_var offset)
    = o₁ at *
  generalize eval env₂ (ElaboratedCircuit.output (Ragequit.main maxDepth hn) input_var offset)
    = o₂ at *
  cases o₁; cases o₂
  simp_all

theorem Transact.outputs_determined {nInputs mOutputs stateMaxDepth keystoreMaxDepth
      associationSetMaxDepth : ℕ} [NeZero nInputs] [NeZero mOutputs]
    (hsize : nInputs + mOutputs < 2^64)
    (hS : 2^stateMaxDepth < BN254_PRIME) (hK : 2^keystoreMaxDepth < BN254_PRIME)
    (hA : 2^associationSetMaxDepth < BN254_PRIME)
    (hSd : stateMaxDepth < 2^6) (hKd : keystoreMaxDepth < 2^6) (hAd : associationSetMaxDepth < 2^6)
    (offset : ℕ) (env₁ env₂ : Environment F)
    (input_var : Var (Transact.Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth
      associationSetMaxDepth) F)
    (input : Transact.Inputs nInputs mOutputs stateMaxDepth keystoreMaxDepth
      associationSetMaxDepth F)
    (h₁ : eval env₁ input_var = input) (h₂ : eval env₂ input_var = input)
    (hc₁ : ConstraintsHold.Soundness env₁
      (Transact.main hsize hS hK hA input_var |>.operations offset))
    (hc₂ : ConstraintsHold.Soundness env₂
      (Transact.main hsize hS hK hA input_var |>.operations offset)) :
    eval env₁ (ElaboratedCircuit.output (Transact.main hsize hS hK hA) input_var offset) =
      eval env₂ (ElaboratedCircuit.output (Transact.main hsize hS hK hA) input_var offset) := by
  obtain ⟨⟨-, hn₁, hc₁⟩, -⟩ :=
    Transact.soundness hsize hS hK hA hSd hKd hAd offset env₁ input_var input h₁ trivial hc₁
  obtain ⟨⟨-, hn₂, hc₂⟩, -⟩ :=
    Transact.soundness hsize hS hK hA hSd hKd hAd offset env₂ input_var input h₂ trivial hc₂
  generalize eval env₁ (ElaboratedCircuit.output (Transact.main hsize hS hK hA) input_var offset)
    = o₁ at *
  generalize eval env₂ (ElaboratedCircuit.output (Transact.main hsize hS hK hA) input_var offset)
    = o₂ at *
  obtain ⟨n₁, c₁⟩ := o₁
  obtain ⟨n₂, c₂⟩ := o₂
  congr 1
  · ext i hi
    exact (hn₁ ⟨i, hi⟩).trans (hn₂ ⟨i, hi⟩).symm
  · ext j hj
    exact (hc₁ ⟨j, hj⟩).trans (hc₂ ⟨j, hj⟩).symm

end PP
