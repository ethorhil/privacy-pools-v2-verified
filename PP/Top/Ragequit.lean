import PP.Top.Path

/-!
# Top theorem, ragequit part: `RagequitSound` (R1 to R3) and R4

Against the statement pinned in `lakefile.lean`, for the instantiation of `PP/Main.lean`
(`H`, `RSig`, `pathOf`). `RAccepts pub w`: some signal vector `s` reads as `pub` and `RSig` holds
for `s` and `w`, that is the FLAT constraints of `PP.Main.Ragequit.ops` (subcircuits included).

The bridge from the flat constraints to `PP.Ragequit.soundness` and `PP.Ragequit.completeness`
is CLean's own (`Clean/Circuit/Foundations.lean`), as in `PP/Top/Deposit.lean`: `circuit` bundles
the copied ragequit circuit at the deployed depth 18 with its two theorems.

- soundness (`flat_sound`): `GeneralFormalCircuit.spec_of_constraintsHold`; the circuit declares
  no channel with guarantees, so the flat guarantees hold in every environment (`fullGuarantees`).
- completeness (`flat_complete`): `GeneralFormalCircuit.exists_constraintsHold`, the honest prover
  environment (empty prover data, default hint) with the input at variables `0` to `28`.
- R1 by `PP.Top.nodeAt_eq_climb`; R2, R3 by unfolding the statement's hash names.
- R4: `PPStatement.membershipComplete` gives a path of length at most `imtDepth K.length ≤ 18`;
  `PP.Top.pathOf_realizable` writes it as siblings, index and depth; `nodeAt_eq_climb` gives the
  root the circuit computes. Metadata is `METADATA_STANDARD = 0`.
-/

namespace PP.Top.Ragequit

open Specs.Poseidon (BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 params_t5 poseidon)
open PP.Main (H pathOf)
open PP.Main.Ragequit (depth two_pow_depth_lt numInputs inputVars ops outputVars)
open PPStatement (climb RagequitPublic RagequitWitness)

theorem hmax : depth < 2^6 := by unfold depth; decide

set_option maxRecDepth 8000 in
theorem requirementsChannelsLawful (input : Var (PP.Ragequit.Inputs depth) PP.Main.F)
    (offset : ℕ) :
    ((PP.Ragequit.main depth two_pow_depth_lt input).operations offset).RequirementsChannelsLawful
      (PP.Ragequit.elaborated depth two_pow_depth_lt).channelsWithGuarantees [] := by
  simp only [circuit_norm, seval, PP.Ragequit.main]
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])

theorem computableWitnesses :
    FormalCircuitBase.ComputableWitnesses (F := PP.Main.F) (Input := PP.Ragequit.Inputs depth)
      (Output := PP.Ragequit.Outputs) (PP.Ragequit.main depth two_pow_depth_lt) := by
  computable_witnesses

/-- The copied ragequit circuit at depth 18 with its two proved theorems, bundled. -/
def circuit : GeneralFormalCircuit PP.Main.F (PP.Ragequit.Inputs depth) PP.Ragequit.Outputs where
  main := PP.Ragequit.main depth two_pow_depth_lt
  elaborated := PP.Ragequit.elaborated depth two_pow_depth_lt
  Spec input out _ := PP.Ragequit.Spec depth input out
  ProverAssumptions input _ _ := PP.Ragequit.ProverAssumptions depth input
  soundness := PP.Ragequit.soundness depth two_pow_depth_lt hmax
  completeness := PP.Ragequit.completeness depth two_pow_depth_lt hmax
  requirementsChannelsLawful := requirementsChannelsLawful
  computableWitnesses := computableWitnesses

/-- The flat guarantees hold in every environment: no interaction has guarantees. -/
theorem fullGuarantees (env : Environment PP.Main.F) : ops.FullGuarantees env := by
  have h := circuit.base.in_channels_or_guarantees_full inputVars numInputs env
  have hc : circuit.base.channelsWithGuarantees = [] := rfl
  rw [hc] at h
  intro i hi
  rcases h i hi with h | h
  · simp at h
  · exact h

/-- Flat constraints imply the circuit's `Spec` on the inputs and the outputs. -/
theorem flat_sound (env : Environment PP.Main.F) (h : ops.ConstraintsHold env) :
    PP.Ragequit.Spec depth (eval env inputVars) (eval env outputVars) := by
  have hs := (circuit.spec_of_constraintsHold numInputs env inputVars trivial h
    (fullGuarantees env)).1
  have ho : circuit.output inputVars numInputs = outputVars :=
    ((PP.Ragequit.elaborated depth two_pow_depth_lt).output_eq inputVars numInputs).symm
  rw [ho] at hs
  exact hs

/-- Every input that meets the prover assumptions has an environment that holds it and satisfies
the flat constraints. -/
theorem flat_complete (i : PP.Ragequit.Inputs depth PP.Main.F)
    (hi : PP.Ragequit.ProverAssumptions depth i) :
    ∃ env : Environment PP.Main.F, ops.ConstraintsHold env ∧ eval env inputVars = i := by
  obtain ⟨env, -, -, h_in, h_c, -⟩ := circuit.exists_constraintsHold i (.empty _) default hi
  refine ⟨env.toEnvironment, h_c, ?_⟩
  rw [ProvableType.eval_varFromOffset_prover] at h_in
  rw [PP.Main.Ragequit.inputVars, ProvableType.eval_varFromOffset]
  exact h_in

/-! ## The statement side -/

/-- The ragequit relation of the top statement: some signal vector with these public values is
accepted by `PP.Main.RSig`. -/
def RAccepts (pub : RagequitPublic) (w : RagequitWitness) : Prop :=
  ∃ s, RagequitPublic.ofSignals s = pub ∧ PP.Main.RSig s w

/-- What an accepted pair says: the circuit's `Spec` holds for the input built from the public
values, the witness and some keystore siblings, index and depth that read as the witness path. -/
theorem read {pub : RagequitPublic} {w : RagequitWitness} (h : RAccepts pub w) :
    ∃ (li : PP.Main.F) (sib : Vector PP.Main.F depth) (kd : PP.Main.F),
      PP.Ragequit.Spec depth
        { keystoreRoot := pub.keystoreRoot, ownerAddress := pub.owner, value := pub.value,
          tokenId := pub.tokenId, label := pub.label, noteSecret := w.secret,
          metadata := w.metadata, privateNullifyingKey := w.nullifyingKey,
          privateRevocableKey := w.revocableKey, keystoreLeafIndex := li,
          keystoreSiblings := sib, keystoreTreeDepth := kd }
        { nullifierHash := pub.nullifierHash, commitment := pub.commitment } ∧
      pathOf sib li kd = w.keystorePath := by
  obtain ⟨s, rfl, env, hc, hin, hout⟩ := h
  have hs := flat_sound env hc
  rw [hout] at hs
  obtain ⟨x, hx⟩ : ∃ x, eval env inputVars = x := ⟨_, rfl⟩
  rw [hx] at hs hin
  obtain ⟨kr, ow, v, t, l, ns, md, nk, rk, li, sib, kd⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hin
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨li, sib, kd, hs, h10⟩

theorem r1 : PPStatement.R1_Authorised H RAccepts := by
  intro pub w h
  obtain ⟨li, sib, kd, hs, hp⟩ := read h
  obtain ⟨-, hkd, -, hroot, -, -⟩ := hs
  rw [← hp]
  exact (nodeAt_eq_climb _ _ _ _ hkd).symm.trans hroot.symm

theorem r2 : PPStatement.R2_NoteOpens H RAccepts := by
  intro pub w h
  obtain ⟨li, sib, kd, hs, -⟩ := read h
  obtain ⟨-, -, -, -, hc, -⟩ := hs
  exact hc

theorem r3 : PPStatement.R3_Nullifier H RAccepts := by
  intro pub w h
  obtain ⟨li, sib, kd, hs, -⟩ := read h
  obtain ⟨-, -, -, -, hc, hn⟩ := hs
  exact hn.trans (congrArg (fun c => poseidon params_t3 #v[w.nullifyingKey, c]) hc.symm)

/-- Soundness of the ragequit copy: R1 to R3. -/
theorem ragequitSound : PPStatement.RagequitSound H RAccepts := ⟨r1, r2, r3⟩

/-! ## R4 -/

theorem outputs_eq (o : PP.Ragequit.Outputs PP.Main.F) (a b : PP.Main.F)
    (hc : o.commitment = a) (hn : o.nullifierHash = b) :
    o = { nullifierHash := b, commitment := a } := by
  obtain ⟨_, _⟩ := o
  subst hc hn
  rfl

theorem r4 : PPStatement.R4_RagequitComplete H RAccepts := by
  intro K RK owner nk rk s value token label hroot hmem _ hdepth _ htok _ _ _ _ _ _
  obtain ⟨path, hclimb, hlen⟩ := PPStatement.membershipComplete H.h2 K _ RK hroot hmem
  have hp : path.length ≤ depth := by
    have : PPStatement.KEYSTORE_MAX_DEPTH = depth := rfl
    omega
  obtain ⟨sib, idx, dep, hpath, hdep, hidx⟩ := pathOf_realizable two_pow_depth_lt path hp
  let x : PP.Ragequit.Inputs depth PP.Main.F :=
    { keystoreRoot := RK, ownerAddress := owner, value := value, tokenId := token,
      label := label, noteSecret := s, metadata := PPStatement.METADATA_STANDARD,
      privateNullifyingKey := nk, privateRevocableKey := rk, keystoreLeafIndex := idx,
      keystoreSiblings := sib, keystoreTreeDepth := dep }
  have hkd : dep.val ≤ depth := hdep ▸ hp
  have hx : PP.Ragequit.ProverAssumptions depth x := by
    refine ⟨htok, hkd, hidx, ?_⟩
    refine Eq.trans ?_ (nodeAt_eq_climb (PP.Ragequit.keystoreLeafOf x) sib idx dep hkd).symm
    refine Eq.trans hclimb.symm ?_
    exact congrArg (climb H.h2 (PP.Ragequit.keystoreLeafOf x)) hpath.symm
  obtain ⟨env, hc, hin⟩ := flat_complete x hx
  have hs := flat_sound env hc
  rw [hin] at hs
  obtain ⟨-, -, -, -, hcm, hn⟩ := hs
  refine ⟨path, ![_, _, RK, owner, value, token, label], rfl, env, hc, ?_, ?_⟩
  · rw [hin]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpath⟩
  · exact outputs_eq _ _ _ hcm hn

end PP.Top.Ragequit
