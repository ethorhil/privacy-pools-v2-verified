import PP.Top.Ragequit
import PP.Circuit.Comparators

/-!
# Ragequit mutants (seeded bugs)

`main fl` is the copied `PP.Ragequit.main` (`PP/Circuit/Ragequit.lean`) with one `Bool` per seeded
bug; `true` = the source line is present. With every flag true the operations are the copy's
(`copy_ops`, by `rfl`). A mutant is one flag set to `false`:

- `depth6 = false`: no `Num2Bits(6)` on `keystoreTreeDepth`.
- `nullifierCommit = false`: the nullifier is `Poseidon(privateNullifyingKey, noteAddressHash)`
  instead of `Poseidon(privateNullifyingKey, commitment)`.
- `token160 = false`: no `Num2Bits(160)` on `tokenId`.

The reading `RSigM fl` is `PP.Main.RSig` with the mutant's operations and outputs, and
`RAcceptsM fl` is `PP.Top.Ragequit.RAccepts` with `RSigM fl`.

To exhibit an accepted pair, a mutant needs an assignment satisfying all its flat constraints. It
comes from CLean's `GeneralFormalCircuit.exists_constraintsHold` applied to a bundled circuit
whose flattened constraints are the mutant's:
- nullifier mutant: `NF.mainNF` has the same operations as `main` with that flag off (`rfl`).
- depth mutant: `D6.mainD6` uses `PP.Comparators.LessEqThan` in place of CLean's
  `Circomlib.LessEqThan`: the same flattened constraints (`D6.constraints_eq`), with a
  description that holds for every input. CLean's `LessEqThan(6)` assumes `in[0] < 2^6`, which is
  exactly what the missing `Num2Bits(6)` no longer provides, so its completeness cannot be used
  for `keystoreTreeDepth = p - 1`.

Results:
- `depth6_caught`: R1 refutes the depth mutant. `keystoreTreeDepth = p - 1` gives
  `LessEqThan(6)` the difference `p - 1 + 64 - 19 = 44 < 64`, so its output is 1;
  `BinaryMerkleRoot` outputs 0 for a depth above 18, so `keystoreRoot = 0` is accepted, while the
  witness path (`pathOf`, all 18 levels for this depth) climbs from the owner's leaf to a non-zero
  root (kernel evaluation of Poseidon).
- `nullifier_caught`: R3 refutes the nullifier mutant (kernel evaluation: the two nullifiers
  differ on a concrete input).
- `token160_sound`: the token mutant still meets R1 to R3; nothing in the statement catches it
  (the token bound is the contract's, `PL:219-223`; R4 assumes `token < 2^160`).
- `RAcceptsM_copy`: with no flag off the reading is `PP.Top.Ragequit.RAccepts` (`rfl`).
-/

namespace PP.Mutants.Ragequit

open Specs.Poseidon (F BN254_PRIME)
open Specs.PoseidonOptimized (params_t2 params_t3 params_t4 params_t5 poseidon)
open PP.Ragequit (Inputs Outputs)
open PPStatement (climb RagequitPublic RagequitWitness)

structure Flags where
  depth6 : Bool
  nullifierCommit : Bool
  token160 : Bool

def Flags.copy : Flags := ⟨true, true, true⟩

/-- The flagged copy. Everything but the three flagged lines is `PP.Ragequit.main` verbatim. -/
def main (fl : Flags) (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME)
    (input : Var (Inputs maxDepth) F) : Circuit F (Var Outputs F) := do
  -- TOKEN ID RANGE CHECK (flag token160)
  if fl.token160 then
    let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
    pure ()
  -- 1. Validate keystoreTreeDepth <= maxDepth (flag depth6 on the Num2Bits(6))
  if fl.depth6 then
    let _keystoreDepthRange ← Circomlib.Num2Bits.circuit 6 PP.Ragequit.two_pow_6_lt
      input.keystoreTreeDepth
    pure ()
  let keystoreDepthCheck ← Circomlib.LessEqThan.circuit 6 PP.Ragequit.two_pow_7_lt
    (input.keystoreTreeDepth, .const (maxDepth : F))
  keystoreDepthCheck === 1
  -- 2. Compute authDigest for authType = 0
  let authDigestHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[0, input.privateRevocableKey]
  -- 3. Compute keystore leaf using helper
  let keyLeaf ← PP.KeystoreLeaf.circuit
    { ownerAddress := input.ownerAddress, privateNullifyingKey := input.privateNullifyingKey,
      authDigest := authDigestHasher }
  -- 4. Verify keystore inclusion
  let authorizationProof ← PP.BinaryMerkleRoot.circuit maxDepth hn
    { leaf := keyLeaf, depth := input.keystoreTreeDepth, index := input.keystoreLeafIndex,
      siblings := input.keystoreSiblings }
  authorizationProof === input.keystoreRoot
  -- NOTE COMMITMENT RECONSTRUCTION
  let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.ownerAddress, input.noteSecret]
  let noteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := noteAddrHasher, tokenId := input.tokenId, value := input.value,
      metadata := input.metadata, label := input.label }
  let commitment := noteCommitment
  -- NULLIFIER GENERATION (flag nullifierCommit on the second input)
  let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.privateNullifyingKey, bif fl.nullifierCommit then noteCommitment else noteAddrHasher]
  return { nullifierHash := nullifierHasher, commitment := commitment }

/-- With no flag off, the harness is the copy. -/
theorem copy_ops (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F)
    (n : ℕ) :
    (main Flags.copy maxDepth hn input).operations n =
      (PP.Ragequit.main maxDepth hn input).operations n := rfl

theorem copy_output (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME)
    (input : Var (Inputs maxDepth) F) (n : ℕ) :
    (main Flags.copy maxDepth hn input).output n =
      (PP.Ragequit.main maxDepth hn input).output n := rfl

/-! ## The reading, as `PP.Main.RSig` and `PP.Top.Ragequit.RAccepts` -/

open PP.Main.Ragequit (depth two_pow_depth_lt numInputs inputVars)

def opsM (fl : Flags) : Operations F :=
  (main fl depth two_pow_depth_lt inputVars).operations numInputs

def outputVarsM (fl : Flags) : Var Outputs F :=
  (main fl depth two_pow_depth_lt inputVars).output numInputs

def RSigM (fl : Flags) (s : Fin 7 → PPStatement.F) (w : RagequitWitness) : Prop :=
  ∃ env : Environment F,
    (opsM fl).ConstraintsHold env ∧
    (let e := eval env inputVars
     e.keystoreRoot = s 2 ∧ e.ownerAddress = s 3 ∧ e.value = s 4 ∧ e.tokenId = s 5 ∧
     e.label = s 6 ∧
     e.noteSecret = w.secret ∧ e.metadata = w.metadata ∧
     e.privateNullifyingKey = w.nullifyingKey ∧ e.privateRevocableKey = w.revocableKey ∧
     PP.Main.pathOf e.keystoreSiblings e.keystoreLeafIndex e.keystoreTreeDepth = w.keystorePath) ∧
    eval env (outputVarsM fl) = { nullifierHash := s 0, commitment := s 1 }

def RAcceptsM (fl : Flags) (pub : RagequitPublic) (w : RagequitWitness) : Prop :=
  ∃ s, RagequitPublic.ofSignals s = pub ∧ RSigM fl s w

theorem opsM_copy : opsM Flags.copy = PP.Main.Ragequit.ops := rfl
theorem outputVarsM_copy : outputVarsM Flags.copy = PP.Main.Ragequit.outputVars := rfl
theorem RAcceptsM_copy : RAcceptsM Flags.copy = PP.Top.Ragequit.RAccepts := rfl

/-- The witness read from an input. -/
def wOf (x : Inputs depth F) : RagequitWitness :=
  { secret := x.noteSecret, metadata := x.metadata, nullifyingKey := x.privateNullifyingKey,
    revocableKey := x.privateRevocableKey,
    keystorePath := PP.Main.pathOf x.keystoreSiblings x.keystoreLeafIndex x.keystoreTreeDepth }

/-- The signals read from an input and an output. -/
def sOf (x : Inputs depth F) (o : Outputs F) : Fin 7 → PPStatement.F :=
  ![o.nullifierHash, o.commitment, x.keystoreRoot, x.ownerAddress, x.value, x.tokenId, x.label]

/-- An assignment satisfying the mutant's constraints with input `x` gives an accepted pair. -/
theorem accepted (fl : Flags) (env : Environment F) (x : Inputs depth F)
    (hc : (opsM fl).ConstraintsHold env) (hin : eval env inputVars = x) :
    RAcceptsM fl (RagequitPublic.ofSignals (sOf x (eval env (outputVarsM fl)))) (wOf x) := by
  refine ⟨_, rfl, env, hc, ?_, rfl⟩
  rw [hin]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The depth mutant: a bundle with the same constraints -/

namespace D6

/-- `main {Flags.copy with depth6 := false}` with `PP.Comparators.LessEqThan` (same flattened
constraints as CLean's). -/
def mainD6 (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F) :
    Circuit F (Var Outputs F) := do
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let keystoreDepthCheck ← PP.Comparators.LessEqThan.circuit 6 PP.Ragequit.two_pow_7_lt
    (input.keystoreTreeDepth, .const (maxDepth : F))
  keystoreDepthCheck === 1
  let authDigestHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[0, input.privateRevocableKey]
  let keyLeaf ← PP.KeystoreLeaf.circuit
    { ownerAddress := input.ownerAddress, privateNullifyingKey := input.privateNullifyingKey,
      authDigest := authDigestHasher }
  let authorizationProof ← PP.BinaryMerkleRoot.circuit maxDepth hn
    { leaf := keyLeaf, depth := input.keystoreTreeDepth, index := input.keystoreLeafIndex,
      siblings := input.keystoreSiblings }
  authorizationProof === input.keystoreRoot
  let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.ownerAddress, input.noteSecret]
  let noteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := noteAddrHasher, tokenId := input.tokenId, value := input.value,
      metadata := input.metadata, label := input.label }
  let commitment := noteCommitment
  let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.privateNullifyingKey, noteCommitment]
  return { nullifierHash := nullifierHasher, commitment := commitment }

theorem constraints_eq :
    (opsM {Flags.copy with depth6 := false}).constraints =
      ((mainD6 depth two_pow_depth_lt inputVars).operations numInputs).constraints := rfl

theorem lookups_eq :
    (opsM {Flags.copy with depth6 := false}).lookups =
      ((mainD6 depth two_pow_depth_lt inputVars).operations numInputs).lookups := rfl

instance elaborated (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    ElaboratedCircuit F (Inputs maxDepth) Outputs (mainD6 maxDepth hn) := by
  elaborate_circuit

def ProverAssumptions (maxDepth : ℕ) (input : Inputs maxDepth F) : Prop :=
  input.tokenId.val < 2^160 ∧
  PP.Comparators.LessEqThan.ProverAssumptions 6 (input.keystoreTreeDepth, (maxDepth : F)) ∧
  (input.keystoreTreeDepth + (2^6 : F) - ((maxDepth : F) + 1)).val < 2^6 ∧
  input.keystoreLeafIndex.val < 2^maxDepth ∧
  input.keystoreRoot = if input.keystoreTreeDepth.val ≤ maxDepth then
    PP.BinaryMerkleRoot.nodeAt (PP.Ragequit.keystoreLeafOf input) input.keystoreSiblings
      (Utils.Bits.fieldToBits maxDepth input.keystoreLeafIndex) input.keystoreTreeDepth.val
    else 0

theorem soundness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    GeneralFormalCircuit.Soundness F (Input := Inputs maxDepth) (Output := Outputs)
      (mainD6 maxDepth hn) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [mainD6, Circomlib.Num2Bits.circuit, PP.Comparators.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.NoteCommitment.circuit]

theorem completeness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    GeneralFormalCircuit.Completeness F (Input := Inputs maxDepth) (Output := Outputs)
      (mainD6 maxDepth hn) (fun input _ _ => ProverAssumptions maxDepth input)
      (fun _ _ _ => True) := by
  circuit_proof_start [mainD6, Circomlib.Num2Bits.circuit, PP.Comparators.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.NoteCommitment.circuit]
  obtain ⟨-, hLe, hAuth, hLeaf, hBMR, -⟩ := h_env
  obtain ⟨hTok, hPA, hOne, hIdx, hRootA⟩ := h_assumptions
  simp only [Circomlib.Poseidon.Spec, PP.KeystoreLeaf.Spec, PP.BinaryMerkleRoot.Spec,
    PP.BinaryMerkleRoot.ProverAssumptions] at hAuth hLeaf hBMR ⊢
  obtain ⟨-, hle⟩ := hLe hPA
  obtain ⟨-, hRoot⟩ := hBMR hIdx
  have hL := hLeaf.trans (congrArg (fun z => poseidon Specs.PoseidonOptimized.params_t4
    #v[input_ownerAddress, PP.KeystoreLeaf.nullifyingKeyHashOf input_privateNullifyingKey, z]) hAuth)
  simp only [PP.Ragequit.keystoreLeafOf] at hRootA
  refine ⟨hTok, hPA, hle.trans (ite_eq_left hOne), hIdx, ?_⟩
  refine Eq.trans (congrArg env.get (by omega)) (hRoot.trans (Eq.trans ?_ hRootA.symm))
  exact congrArg (fun z => if ZMod.val input_keystoreTreeDepth ≤ maxDepth then
      PP.BinaryMerkleRoot.nodeAt z input_keystoreSiblings
        (Utils.Bits.fieldToBits maxDepth input_keystoreLeafIndex) (ZMod.val input_keystoreTreeDepth)
      else 0)
    (Eq.trans (congrArg env.get (by omega)) hL)

set_option maxRecDepth 8000 in
theorem requirementsChannelsLawful (input : Var (Inputs depth) F) (offset : ℕ) :
    ((mainD6 depth two_pow_depth_lt input).operations offset).RequirementsChannelsLawful
      (elaborated depth two_pow_depth_lt).channelsWithGuarantees [] := by
  simp only [circuit_norm, seval, mainD6]
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])

theorem computableWitnesses :
    FormalCircuitBase.ComputableWitnesses (F := F) (Input := Inputs depth)
      (Output := Outputs) (mainD6 depth two_pow_depth_lt) := by
  computable_witnesses

/-- The bundle: the depth mutant's constraints, with an assumption-free comparator. -/
def circuit : GeneralFormalCircuit F (Inputs depth) Outputs where
  main := mainD6 depth two_pow_depth_lt
  elaborated := elaborated depth two_pow_depth_lt
  Spec _ _ _ := True
  ProverAssumptions input _ _ := ProverAssumptions depth input
  soundness := soundness depth two_pow_depth_lt
  completeness := completeness depth two_pow_depth_lt
  requirementsChannelsLawful := requirementsChannelsLawful
  computableWitnesses := computableWitnesses

theorem flat_complete (i : Inputs depth F) (hi : ProverAssumptions depth i) :
    ∃ env : Environment F, (opsM {Flags.copy with depth6 := false}).ConstraintsHold env ∧
      eval env inputVars = i := by
  obtain ⟨env, -, -, h_in, h_c, -⟩ := circuit.exists_constraintsHold i (.empty _) default hi
  refine ⟨env.toEnvironment, ?_, ?_⟩
  · unfold Operations.ConstraintsHold at h_c ⊢
    rw [constraints_eq, lookups_eq]
    exact h_c
  · rw [ProvableType.eval_varFromOffset_prover] at h_in
    rw [PP.Main.Ragequit.inputVars, ProvableType.eval_varFromOffset]
    exact h_in

/-- Depth `p - 1`, keystore root 0, all siblings 0, index 0. -/
def xD6 : Inputs depth F :=
  { keystoreRoot := 0, ownerAddress := 1, value := 1, tokenId := 0, label := 0, noteSecret := 0,
    metadata := 0, privateNullifyingKey := 1, privateRevocableKey := 1, keystoreLeafIndex := 0,
    keystoreSiblings := Vector.replicate depth 0, keystoreTreeDepth := -1 }

theorem xD6_assumptions : ProverAssumptions depth xD6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ZMod.val (0 : F) < 2^160
    rw [ZMod.val_zero]; norm_num
  · show ZMod.val ((-1 : F) + (2^6 : F) - (((depth : ℕ) : F) + 1)) < 2^(6+1)
    decide +kernel
  · show ZMod.val ((-1 : F) + (2^6 : F) - (((depth : ℕ) : F) + 1)) < 2^6
    decide +kernel
  · show ZMod.val (0 : F) < 2^depth
    rw [ZMod.val_zero]; positivity
  · have h : ¬ (ZMod.val (-1 : F) ≤ depth) := by decide +kernel
    exact (ite_eq_right h).symm

/-- The witness path of `xD6` (all 18 levels) does not climb from the owner's leaf to 0. -/
theorem climb_ne :
    climb PP.Main.H.h2 (PPStatement.keystoreLeaf PP.Main.H xD6.ownerAddress
      (PPStatement.nullifyingKeyHash PP.Main.H xD6.privateNullifyingKey)
      (PPStatement.authDigest PP.Main.H xD6.privateRevocableKey))
      (PP.Main.pathOf xD6.keystoreSiblings xD6.keystoreLeafIndex xD6.keystoreTreeDepth) ≠
    xD6.keystoreRoot := by
  intro h
  have h2 := congrArg ZMod.val h
  revert h2
  decide +kernel

end D6

/-- Without `Num2Bits(6)` on `keystoreTreeDepth`, R1 fails: depth `p - 1` passes `LessEqThan(6)`,
`BinaryMerkleRoot` outputs 0, and `keystoreRoot = 0` is accepted for a leaf whose 18-level path
does not climb to 0. -/
theorem depth6_caught :
    ¬ PPStatement.R1_Authorised PP.Main.H (RAcceptsM {Flags.copy with depth6 := false}) := by
  intro h
  obtain ⟨env, hc, hin⟩ := D6.flat_complete D6.xD6 D6.xD6_assumptions
  have hacc := accepted _ env D6.xD6 hc hin
  have h1 := h _ _ hacc
  exact D6.climb_ne h1

/-! ## The nullifier mutant -/

namespace NF

/-- `main {Flags.copy with nullifierCommit := false}`, written out (same operations, `ops_eq`). -/
def mainNF (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F) :
    Circuit F (Var Outputs F) := do
  let _tokenIdRangeCheck ← Circomlib.Num2Bits.circuit 160 two_pow_160_lt input.tokenId
  let _keystoreDepthRange ← Circomlib.Num2Bits.circuit 6 PP.Ragequit.two_pow_6_lt
    input.keystoreTreeDepth
  let keystoreDepthCheck ← Circomlib.LessEqThan.circuit 6 PP.Ragequit.two_pow_7_lt
    (input.keystoreTreeDepth, .const (maxDepth : F))
  keystoreDepthCheck === 1
  let authDigestHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[0, input.privateRevocableKey]
  let keyLeaf ← PP.KeystoreLeaf.circuit
    { ownerAddress := input.ownerAddress, privateNullifyingKey := input.privateNullifyingKey,
      authDigest := authDigestHasher }
  let authorizationProof ← PP.BinaryMerkleRoot.circuit maxDepth hn
    { leaf := keyLeaf, depth := input.keystoreTreeDepth, index := input.keystoreLeafIndex,
      siblings := input.keystoreSiblings }
  authorizationProof === input.keystoreRoot
  let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.ownerAddress, input.noteSecret]
  let noteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := noteAddrHasher, tokenId := input.tokenId, value := input.value,
      metadata := input.metadata, label := input.label }
  let commitment := noteCommitment
  let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.privateNullifyingKey, noteAddrHasher]
  return { nullifierHash := nullifierHasher, commitment := commitment }

theorem ops_eq :
    opsM {Flags.copy with nullifierCommit := false} =
      (mainNF depth two_pow_depth_lt inputVars).operations numInputs := rfl

instance elaborated (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    ElaboratedCircuit F (Inputs maxDepth) Outputs (mainNF maxDepth hn) := by
  elaborate_circuit

theorem output_eq :
    outputVarsM {Flags.copy with nullifierCommit := false} =
      (elaborated depth two_pow_depth_lt).output inputVars numInputs :=
  (elaborated depth two_pow_depth_lt).output_eq inputVars numInputs

/-- What the mutant outputs. -/
def Spec {maxDepth : ℕ} (input : Inputs maxDepth F) (output : Outputs F) : Prop :=
  output.nullifierHash = PP.Main.H.h2 input.privateNullifyingKey
    (PP.Main.H.h2 input.ownerAddress input.noteSecret) ∧
  output.commitment = PP.Ragequit.commitmentOf input

theorem soundness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    GeneralFormalCircuit.Soundness F (Input := Inputs maxDepth) (Output := Outputs)
      (mainNF maxDepth hn) (fun _ _ => True) (fun input output _ => Spec input output) := by
  circuit_proof_start [mainNF, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec, Circomlib.Poseidon.Poseidon2.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.NoteCommitment.circuit]
  obtain ⟨-, -, -, -, -, -, -, -, hNA, hC, hN⟩ := h_holds
  simp only [PP.NoteCommitment.Spec] at hC
  simp only [PP.Main.H, PP.Ragequit.commitmentOf]
  have hC' := hC.trans (congrArg (fun z => poseidon params_t3
    #v[PP.NoteCommitment.precommitmentOf z input_tokenId input_value input_metadata, input_label])
    (Eq.trans (congrArg env.get (by omega)) hNA))
  refine ⟨?_, Eq.trans (congrArg env.get (by omega)) hC'⟩
  exact Eq.trans (congrArg env.get (by omega)) (hN.trans (congrArg
    (fun z => poseidon params_t3 #v[input_privateNullifyingKey, z])
    (Eq.trans (congrArg env.get (by omega)) hNA)))

theorem completeness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (hmax : maxDepth < 2^6) :
    GeneralFormalCircuit.Completeness F (Input := Inputs maxDepth) (Output := Outputs)
      (mainNF maxDepth hn) (fun input _ _ => PP.Ragequit.ProverAssumptions maxDepth input)
      (fun _ _ _ => True) := by
  circuit_proof_start [mainNF, PP.Ragequit.ProverAssumptions, Circomlib.Num2Bits.circuit,
    Circomlib.LessEqThan.circuit, Circomlib.Poseidon.circuit, Circomlib.Poseidon.Poseidon2.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.NoteCommitment.circuit]
  obtain ⟨-, -, hLe, hAuth, hLeaf, hBMR, -⟩ := h_env
  obtain ⟨hTok, hdepth, hIdx, hRootA⟩ := h_assumptions
  simp only [Circomlib.Poseidon.Spec, PP.KeystoreLeaf.Spec, PP.BinaryMerkleRoot.Spec,
    PP.BinaryMerkleRoot.ProverAssumptions] at hAuth hLeaf hBMR ⊢
  have hmv : ZMod.val (maxDepth : F) = maxDepth :=
    ZMod.val_natCast_of_lt (by have := PP.Ragequit.two_pow_6_lt; omega)
  have hD6 : ZMod.val input_keystoreTreeDepth < 2^6 := by omega
  rw [hmv] at hLe
  have hle := hLe ⟨hD6, hmax⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdepth)] at hle
  obtain ⟨-, hRoot⟩ := hBMR hIdx
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdepth)] at hRoot
  have hL := hLeaf.trans (congrArg (fun z => poseidon Specs.PoseidonOptimized.params_t4
    #v[input_ownerAddress, PP.KeystoreLeaf.nullifyingKeyHashOf input_privateNullifyingKey, z]) hAuth)
  simp only [PP.Ragequit.keystoreLeafOf] at hRootA
  refine ⟨hTok, hD6, ⟨hD6, by rw [hmv]; exact hmax⟩, hle, hIdx, ?_⟩
  refine Eq.trans (congrArg env.get (by omega)) (hRoot.trans (Eq.trans ?_ hRootA.symm))
  exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z input_keystoreSiblings
    (Utils.Bits.fieldToBits maxDepth input_keystoreLeafIndex) (ZMod.val input_keystoreTreeDepth))
    (Eq.trans (congrArg env.get (by omega)) hL)

set_option maxRecDepth 8000 in
theorem requirementsChannelsLawful (input : Var (Inputs depth) F) (offset : ℕ) :
    ((mainNF depth two_pow_depth_lt input).operations offset).RequirementsChannelsLawful
      (elaborated depth two_pow_depth_lt).channelsWithGuarantees [] := by
  simp only [circuit_norm, seval, mainNF]
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])

theorem computableWitnesses :
    FormalCircuitBase.ComputableWitnesses (F := F) (Input := Inputs depth)
      (Output := Outputs) (mainNF depth two_pow_depth_lt) := by
  computable_witnesses

def circuit : GeneralFormalCircuit F (Inputs depth) Outputs where
  main := mainNF depth two_pow_depth_lt
  elaborated := elaborated depth two_pow_depth_lt
  Spec input out _ := Spec input out
  ProverAssumptions input _ _ := PP.Ragequit.ProverAssumptions depth input
  soundness := soundness depth two_pow_depth_lt
  completeness := completeness depth two_pow_depth_lt PP.Top.Ragequit.hmax
  requirementsChannelsLawful := requirementsChannelsLawful
  computableWitnesses := computableWitnesses

theorem flat_complete (i : Inputs depth F) (hi : PP.Ragequit.ProverAssumptions depth i) :
    ∃ env : Environment F, (opsM {Flags.copy with nullifierCommit := false}).ConstraintsHold env ∧
      eval env inputVars = i := by
  obtain ⟨env, -, -, h_in, h_c, -⟩ := circuit.exists_constraintsHold i (.empty _) default hi
  refine ⟨env.toEnvironment, ?_, ?_⟩
  · rw [ops_eq]
    exact h_c
  · rw [ProvableType.eval_varFromOffset_prover] at h_in
    rw [PP.Main.Ragequit.inputVars, ProvableType.eval_varFromOffset]
    exact h_in

theorem flat_sound (env : Environment F)
    (h : (opsM {Flags.copy with nullifierCommit := false}).ConstraintsHold env) :
    Spec (eval env inputVars) (eval env (outputVarsM {Flags.copy with nullifierCommit := false})) := by
  rw [ops_eq] at h
  have hg : ((mainNF depth two_pow_depth_lt inputVars).operations numInputs).FullGuarantees env := by
    have hh := circuit.base.in_channels_or_guarantees_full inputVars numInputs env
    have hc : circuit.base.channelsWithGuarantees = [] := rfl
    rw [hc] at hh
    intro i hi
    rcases hh i hi with hh | hh
    · simp at hh
    · exact hh
  have hs := (circuit.spec_of_constraintsHold numInputs env inputVars trivial h hg).1
  rw [output_eq]
  exact hs

/-- Owner 1, secret 0, nullifying key 1, revocable key 1, value 1, depth 0; the root is the
leaf. -/
def bNF : Inputs depth F :=
  { keystoreRoot := 0, ownerAddress := 1, value := 1, tokenId := 0, label := 0,
    noteSecret := 0, metadata := 0, privateNullifyingKey := 1, privateRevocableKey := 1,
    keystoreLeafIndex := 0, keystoreSiblings := Vector.replicate depth 0,
    keystoreTreeDepth := 0 }

def rootNF : F :=
  PP.BinaryMerkleRoot.nodeAt (PP.Ragequit.keystoreLeafOf bNF) bNF.keystoreSiblings
    (Utils.Bits.fieldToBits depth bNF.keystoreLeafIndex) bNF.keystoreTreeDepth.val

def xNF : Inputs depth F := { bNF with keystoreRoot := rootNF }

theorem xNF_assumptions : PP.Ragequit.ProverAssumptions depth xNF := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · show ZMod.val (0 : F) < 2^160
    rw [ZMod.val_zero]; norm_num
  · show ZMod.val (0 : F) ≤ depth
    rw [ZMod.val_zero]; exact Nat.zero_le _
  · show ZMod.val (0 : F) < 2^depth
    rw [ZMod.val_zero]; positivity

/-- On `xNF`, `Poseidon(nk, noteAddressHash) ≠ Poseidon(nk, commitment)`. -/
theorem hne :
    PP.Main.H.h2 xNF.privateNullifyingKey (PP.Main.H.h2 xNF.ownerAddress xNF.noteSecret) ≠
      PP.Main.H.h2 xNF.privateNullifyingKey (PP.Ragequit.commitmentOf xNF) := by
  intro h
  have h2 := congrArg ZMod.val h
  revert h2
  decide +kernel

end NF

/-- With the nullifier taken over the note address hash, R3 fails. -/
theorem nullifier_caught :
    ¬ PPStatement.R3_Nullifier PP.Main.H
      (RAcceptsM {Flags.copy with nullifierCommit := false}) := by
  intro h
  obtain ⟨env, hc, hin⟩ := NF.flat_complete NF.xNF NF.xNF_assumptions
  have hs := NF.flat_sound env hc
  rw [hin] at hs
  obtain ⟨hN, hC⟩ := hs
  have hacc := accepted _ env NF.xNF hc hin
  have h3 := h _ _ hacc
  exact NF.hne (hN.symm.trans (h3.trans (congrArg (PP.Main.H.h2 NF.xNF.privateNullifyingKey) hC)))

/-! ## The token mutant

Without `Num2Bits(160)` on `tokenId` the mutant still meets R1 to R3 (`token160_sound`): the
soundness proof of the copy never uses the token range. The statement bounds the token only on
the contract side (`RagequitPublic.tokenId`, `PL:219-223`), and R4 assumes
`token < 2^160`, so no property of the statement catches this mutant. -/

namespace T

/-- `main {Flags.copy with token160 := false}`, written out (same operations, `ops_eq`). -/
def mainT (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (input : Var (Inputs maxDepth) F) :
    Circuit F (Var Outputs F) := do
  let _keystoreDepthRange ← Circomlib.Num2Bits.circuit 6 PP.Ragequit.two_pow_6_lt
    input.keystoreTreeDepth
  let keystoreDepthCheck ← Circomlib.LessEqThan.circuit 6 PP.Ragequit.two_pow_7_lt
    (input.keystoreTreeDepth, .const (maxDepth : F))
  keystoreDepthCheck === 1
  let authDigestHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[0, input.privateRevocableKey]
  let keyLeaf ← PP.KeystoreLeaf.circuit
    { ownerAddress := input.ownerAddress, privateNullifyingKey := input.privateNullifyingKey,
      authDigest := authDigestHasher }
  let authorizationProof ← PP.BinaryMerkleRoot.circuit maxDepth hn
    { leaf := keyLeaf, depth := input.keystoreTreeDepth, index := input.keystoreLeafIndex,
      siblings := input.keystoreSiblings }
  authorizationProof === input.keystoreRoot
  let noteAddrHasher ← Circomlib.Poseidon.Poseidon2.circuit #v[input.ownerAddress, input.noteSecret]
  let noteCommitment ← PP.NoteCommitment.circuit
    { noteAddressHash := noteAddrHasher, tokenId := input.tokenId, value := input.value,
      metadata := input.metadata, label := input.label }
  let commitment := noteCommitment
  let nullifierHasher ← Circomlib.Poseidon.Poseidon2.circuit
    #v[input.privateNullifyingKey, noteCommitment]
  return { nullifierHash := nullifierHasher, commitment := commitment }

theorem ops_eq :
    opsM {Flags.copy with token160 := false} =
      (mainT depth two_pow_depth_lt inputVars).operations numInputs := rfl

instance elaborated (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    ElaboratedCircuit F (Inputs maxDepth) Outputs (mainT maxDepth hn) := by
  elaborate_circuit

theorem output_eq :
    outputVarsM {Flags.copy with token160 := false} =
      (elaborated depth two_pow_depth_lt).output inputVars numInputs :=
  (elaborated depth two_pow_depth_lt).output_eq inputVars numInputs

/-- `PP.Ragequit.Spec` without the token range. -/
def Spec (maxDepth : ℕ) (input : Inputs maxDepth F) (output : Outputs F) : Prop :=
  input.keystoreTreeDepth.val ≤ maxDepth ∧
  input.keystoreLeafIndex.val < 2^maxDepth ∧
  input.keystoreRoot = PP.BinaryMerkleRoot.nodeAt (PP.Ragequit.keystoreLeafOf input)
    input.keystoreSiblings (Utils.Bits.fieldToBits maxDepth input.keystoreLeafIndex)
    input.keystoreTreeDepth.val ∧
  output.commitment = PP.Ragequit.commitmentOf input ∧
  output.nullifierHash = poseidon params_t3
    #v[input.privateNullifyingKey, PP.Ragequit.commitmentOf input]

/-- The copy's soundness proof without the token range. -/
theorem soundness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) (hmax : maxDepth < 2^6) :
    GeneralFormalCircuit.Soundness F (Input := Inputs maxDepth) (Output := Outputs)
      (mainT maxDepth hn) (fun _ _ => True)
      (fun input output _ => Spec maxDepth input output) := by
  circuit_proof_start [mainT, Circomlib.Num2Bits.circuit, Circomlib.LessEqThan.circuit,
    Circomlib.Poseidon.circuit, Circomlib.Poseidon.Spec, Circomlib.Poseidon.Poseidon2.circuit,
    PP.KeystoreLeaf.circuit, PP.BinaryMerkleRoot.circuit, PP.NoteCommitment.circuit]
  obtain ⟨⟨hD6, -⟩, hLe, hOne, hAuth, hLeaf, hBMR, hEqR, hNA, hC, hN⟩ := h_holds
  simp only [PP.KeystoreLeaf.Spec, PP.BinaryMerkleRoot.Spec, PP.NoteCommitment.Spec] at hLeaf hBMR hC
  obtain ⟨hIdx, hRoot⟩ := hBMR
  have hmv : ZMod.val (maxDepth : F) = maxDepth :=
    ZMod.val_natCast_of_lt (by have := PP.Ragequit.two_pow_6_lt; omega)
  rw [hmv] at hLe
  have hle := hLe ⟨hD6, hmax⟩
  have hdepth : ZMod.val input_keystoreTreeDepth ≤ maxDepth := by
    by_contra hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hle
    exact one_ne_zero (hOne.symm.trans hle)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hdepth)] at hRoot
  have hL := hLeaf.trans (congrArg (fun z => poseidon Specs.PoseidonOptimized.params_t4
    #v[input_ownerAddress, PP.KeystoreLeaf.nullifyingKeyHashOf input_privateNullifyingKey, z]) hAuth)
  have hC' := hC.trans (congrArg (fun z => poseidon params_t3
    #v[PP.NoteCommitment.precommitmentOf z input_tokenId input_value input_metadata, input_label])
    (Eq.trans (congrArg env.get (by omega)) hNA))
  simp only [PP.Ragequit.keystoreLeafOf, PP.Ragequit.commitmentOf]
  refine ⟨hdepth, hIdx, ?_, ?_, ?_⟩
  · refine hEqR.symm.trans (Eq.trans (congrArg env.get (by omega)) (hRoot.trans ?_))
    exact congrArg (fun z => PP.BinaryMerkleRoot.nodeAt z input_keystoreSiblings
      (Utils.Bits.fieldToBits maxDepth input_keystoreLeafIndex) (ZMod.val input_keystoreTreeDepth))
      (Eq.trans (congrArg env.get (by omega)) hL)
  · exact Eq.trans (congrArg env.get (by omega)) hC'
  · exact Eq.trans (congrArg env.get (by omega)) (hN.trans (congrArg
      (fun z => poseidon params_t3 #v[input_privateNullifyingKey, z])
      (Eq.trans (congrArg env.get (by omega)) hC')))

/-- Only soundness is used here; the bundle claims completeness for no input. -/
theorem completeness (maxDepth : ℕ) (hn : 2^maxDepth < BN254_PRIME) :
    GeneralFormalCircuit.Completeness F (Input := Inputs maxDepth) (Output := Outputs)
      (mainT maxDepth hn) (fun _ _ _ => False) (fun _ _ _ => True) := by
  intro _ _ _ _ _ _ h
  exact h.elim

set_option maxRecDepth 8000 in
theorem requirementsChannelsLawful (input : Var (Inputs depth) F) (offset : ℕ) :
    ((mainT depth two_pow_depth_lt input).operations offset).RequirementsChannelsLawful
      (elaborated depth two_pow_depth_lt).channelsWithGuarantees [] := by
  simp only [circuit_norm, seval, mainT]
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])

theorem computableWitnesses :
    FormalCircuitBase.ComputableWitnesses (F := F) (Input := Inputs depth)
      (Output := Outputs) (mainT depth two_pow_depth_lt) := by
  computable_witnesses

def circuit : GeneralFormalCircuit F (Inputs depth) Outputs where
  main := mainT depth two_pow_depth_lt
  elaborated := elaborated depth two_pow_depth_lt
  Spec input out _ := Spec depth input out
  ProverAssumptions _ _ _ := False
  soundness := soundness depth two_pow_depth_lt PP.Top.Ragequit.hmax
  completeness := completeness depth two_pow_depth_lt
  requirementsChannelsLawful := requirementsChannelsLawful
  computableWitnesses := computableWitnesses

theorem flat_sound (env : Environment F)
    (h : (opsM {Flags.copy with token160 := false}).ConstraintsHold env) :
    Spec depth (eval env inputVars) (eval env (outputVarsM {Flags.copy with token160 := false})) := by
  rw [ops_eq] at h
  have hg : ((mainT depth two_pow_depth_lt inputVars).operations numInputs).FullGuarantees env := by
    have hh := circuit.base.in_channels_or_guarantees_full inputVars numInputs env
    have hc : circuit.base.channelsWithGuarantees = [] := rfl
    rw [hc] at hh
    intro i hi
    rcases hh i hi with hh | hh
    · simp at hh
    · exact hh
  have hs := (circuit.spec_of_constraintsHold numInputs env inputVars trivial h hg).1
  rw [output_eq]
  exact hs

theorem read {pub : RagequitPublic} {w : RagequitWitness}
    (h : RAcceptsM {Flags.copy with token160 := false} pub w) :
    ∃ (li : F) (sib : Vector F depth) (kd : F),
      Spec depth
        { keystoreRoot := pub.keystoreRoot, ownerAddress := pub.owner, value := pub.value,
          tokenId := pub.tokenId, label := pub.label, noteSecret := w.secret,
          metadata := w.metadata, privateNullifyingKey := w.nullifyingKey,
          privateRevocableKey := w.revocableKey, keystoreLeafIndex := li,
          keystoreSiblings := sib, keystoreTreeDepth := kd }
        { nullifierHash := pub.nullifierHash, commitment := pub.commitment } ∧
      PP.Main.pathOf sib li kd = w.keystorePath := by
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

end T

/-- Without `Num2Bits(160)` on `tokenId`, R1 to R3 still hold: nothing in the statement catches
this mutant (the token bound is the contract's). -/
theorem token160_sound :
    PPStatement.RagequitSound PP.Main.H (RAcceptsM {Flags.copy with token160 := false}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro pub w h
    obtain ⟨li, sib, kd, hs, hp⟩ := T.read h
    obtain ⟨hkd, -, hroot, -, -⟩ := hs
    rw [← hp]
    exact (PP.Top.nodeAt_eq_climb _ _ _ _ hkd).symm.trans hroot.symm
  · intro pub w h
    obtain ⟨li, sib, kd, hs, -⟩ := T.read h
    obtain ⟨-, -, -, hc, -⟩ := hs
    exact hc
  · intro pub w h
    obtain ⟨li, sib, kd, hs, -⟩ := T.read h
    obtain ⟨-, -, -, hc, hn⟩ := hs
    exact hn.trans (congrArg (fun c => poseidon params_t3 #v[w.nullifyingKey, c]) hc.symm)

end PP.Mutants.Ragequit
