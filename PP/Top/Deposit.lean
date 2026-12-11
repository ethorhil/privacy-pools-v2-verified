import PP.Main

/-!
# Top theorem, deposit part: D1 and D2

Against the statement in `./statement`, like `PP/Main.lean`. `DAccepts` reads the public
signals through `PPStatement.DepositPublic.ofSignals` and asks for `PP.Main.DSig`: the FLAT
constraints of the copied deposit circuit (`Operations.ConstraintsHold`, subcircuits included).

The bridge from the flat constraints to the circuit's `Soundness` and `Completeness` is CLean's
own (`Clean/Circuit/Foundations.lean`), as in the proof of the v1 circuits (a separate
repository). `PP/Circuit/Deposit.lean` proves the two theorems for `main` but does
not bundle them; `circuit` below bundles them (CLean's default tactics discharge
`requirementsChannelsLawful` and `computableWitnesses`).

- soundness: `GeneralFormalCircuit.spec_of_constraintsHold`, given the flat guarantees. The
  circuit has no channel interactions with guarantees (`channelsWithGuarantees = []`), so the
  guarantees follow from `FormalCircuitBase.in_channels_or_guarantees_full` (`fullGuarantees`).
- completeness: `GeneralFormalCircuit.exists_constraintsHold`, the honest prover environment
  built from the circuit's witness generators (empty prover data, default hint), with the input
  at variables `0` to `4`.
-/

namespace PP.Top.Deposit

open PP.Main.Deposit (inputVars ops outputVar numInputs)

/-- The copied deposit circuit with its two proved theorems, bundled. -/
def circuit : GeneralFormalCircuit PP.Main.F PP.Deposit.Inputs field where
  main := PP.Deposit.main
  elaborated := PP.Deposit.elaborated
  Spec input out _ := PP.Deposit.Spec input out
  ProverAssumptions input _ _ := PP.Deposit.ProverAssumptions input
  soundness := PP.Deposit.soundness
  completeness := PP.Deposit.completeness

/-- The flat guarantees hold in every environment: no interaction has guarantees. -/
theorem fullGuarantees (env : Environment PP.Main.F) : ops.FullGuarantees env := by
  have h := circuit.base.in_channels_or_guarantees_full inputVars numInputs env
  have hc : circuit.base.channelsWithGuarantees = [] := rfl
  rw [hc] at h
  intro i hi
  rcases h i hi with h | h
  · simp at h
  · exact h

/-- Flat constraints imply the circuit's `Spec` on the inputs and the output. -/
theorem flat_sound (env : Environment PP.Main.F) (h : ops.ConstraintsHold env) :
    PP.Deposit.Spec (eval env inputVars) (Expression.eval env outputVar) := by
  have hs := (circuit.spec_of_constraintsHold numInputs env inputVars trivial h
    (fullGuarantees env)).1
  have ho : circuit.output inputVars numInputs = outputVar :=
    (PP.Deposit.elaborated.output_eq inputVars numInputs).symm
  rw [ho, ProvableType.eval_field] at hs
  exact hs

/-- Every input that meets the prover assumptions has an environment that holds it and satisfies
the flat constraints. -/
theorem flat_complete (i : PP.Deposit.Inputs PP.Main.F) (hi : PP.Deposit.ProverAssumptions i) :
    ∃ env : Environment PP.Main.F, ops.ConstraintsHold env ∧ eval env inputVars = i := by
  obtain ⟨env, -, -, h_in, h_c, -⟩ := circuit.exists_constraintsHold i (.empty _) default hi
  refine ⟨env.toEnvironment, h_c, ?_⟩
  rw [ProvableType.eval_varFromOffset_prover] at h_in
  rw [PP.Main.Deposit.inputVars, ProvableType.eval_varFromOffset]
  exact h_in

/-! ## The statement side -/

/-- The deposit relation of the top statement: some signal vector with these public values is
accepted by `PP.Main.DSig`. -/
def DAccepts (pub : PPStatement.DepositPublic) (w : PPStatement.DepositWitness) : Prop :=
  ∃ s, PPStatement.DepositPublic.ofSignals s = pub ∧ PP.Main.DSig s w

/-- The circuit's commitment of an input is the statement's commitment of the deposit note. -/
theorem commitmentOf_eq (w : PPStatement.DepositWitness) (token value ctx : PPStatement.F) :
    PP.Deposit.commitmentOf
        { tokenId := token, value := value, context := ctx,
          noteAddressHash := w.addrHash, depositSecret := w.depositSecret } =
      w.commitment PP.Main.H token value := rfl

theorem d1 : PPStatement.D1_DepositNote PP.Main.H DAccepts := by
  rintro pub w ⟨s, rfl, env, hc, hin, hout⟩
  have hs := (flat_sound env hc).2.2
  rw [hin] at hs
  exact hout.symm.trans (hs.trans (commitmentOf_eq w (s 1) (s 2) (s 3)))

theorem d2 : PPStatement.D2_DepositComplete PP.Main.H DAccepts := by
  intro ah ds token value ctx htok hval _ _
  let w : PPStatement.DepositWitness := ⟨ah, ds⟩
  let i : PP.Deposit.Inputs PP.Main.F :=
    { tokenId := token, value := value, context := ctx, noteAddressHash := ah,
      depositSecret := ds }
  obtain ⟨env, hc, hin⟩ := flat_complete i ⟨hval, htok⟩
  refine ⟨![w.commitment PP.Main.H token value, token, value, ctx], rfl, env, hc, hin, ?_⟩
  have hs := (flat_sound env hc).2.2
  rw [hin] at hs
  exact hs.trans (commitmentOf_eq w token value ctx)

end PP.Top.Deposit
