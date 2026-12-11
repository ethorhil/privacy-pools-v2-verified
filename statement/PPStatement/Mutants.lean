import PPStatement.PerLabel

/-!
# Mutants: what each soundness property protects

For each soundness property, a mutant circuit: relations that satisfy every other property and
drop this one, with a concrete executed trace on which a sequence claim (P1, P2 or P3) fails and
no named hash event (`Break`) happens. So each property is needed for the claim named. The table
is in `properties.md`, "What each property protects".

The hash `LH` below is not Poseidon: four linear maps with fixed random weights, chosen only so
that the named computations of each trace are pairwise distinct. That is checked for each trace by
`decide +kernel` (`¬ Break`). A mutant shows that the statement's proof of P1/P2/P3 cannot do
without the property; it says nothing about Poseidon.
-/

namespace PPStatement

namespace Mutants

open scoped BigOperators

deriving instance DecidableEq for HCall

/-- A concrete hash for the counterexamples: linear maps with random weights (seed 20261130). -/
def LH : Hashes where
  h1 a := a * 10109421440718092299732508876269978940117390081581527217528898034705878770686 +
    19023788030891127012937166337463915370812984594730612320183466388948595524313
  h2 a b := a * 43816326681511548319281009348140499181185853059822240059964896898351717381 +
    b * 6796081064535848669324285157867733694138334524417406556482552821684987592984 +
    2141509666433963245562669048420619290945171523916873002294585756051329989803
  h3 a b c := a * 740352459441058788460739398213795367159420422109813186224086251026482111709 +
    b * 1899581886904017564682326808621037398323710899914637520513799494447264722380 +
    c * 7478981399868080186143012137904268541284460245778874418058303006177988269591 +
    20358653224170254757654680286498031284135550694604660499975072644799644749490
  h4 a b c d :=
    a * 18076947244991216062727969080711713466162923988855065483353101205128800212707 +
    b * 1552699149798765903975607871447065679991197582869646083134327709332737541600 +
    c * 6710163315427625498759346939987638965959512691759000076602069953468914588452 +
    d * 21038480805887993282223985479847663500456350438821029612107858981536936221473 +
    6127080594350998895518927524171380803325402266585591705908083655580392983239

/-! ## Mutant relations: every clause but one -/

inductive DCl | d1
  deriving DecidableEq

inductive TCl | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8
  deriving DecidableEq

inductive RCl | r1 | r2 | r3
  deriving DecidableEq

/-- The clause of each transact property, for one assignment. -/
def TCl.holds (H : Hashes) : TCl → (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop
  | .t1, _, _, pub, w => climb H.h2 (w.ownerLeaf H) w.keystorePath = pub.keystoreRoot
  | .t2, n, _, pub, w => ∀ i : Fin n,
      climb H.h2 (commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp)
        (w.inputs i).statePath = pub.stateRoot
  | .t3, n, _, pub, w => ∀ i : Fin n,
      climb H.h2 (labelHash H (w.inputs i).label) (w.inputs i).aspPath = pub.aspRoot
  | .t4, n, _, pub, w => ∀ i : Fin n,
      pub.nullifierHashes i = nullifierHash H w.nullifyingKey (w.inCommitment H i)
  | .t5, _, _, pub, w => ∀ τ : F,
      w.inSum τ = w.outSum τ + (if pub.tokenIdOut = τ then pub.amountOut.val else 0)
  | .t6, _, _, _, w => ∀ τ ℓ : F, w.outSumL τ ℓ ≤ w.inSumL τ ℓ
  | .t7, n, m, _, w => ∀ j : Fin m, ∃ i : Fin n, (w.outputs j).label = (w.inputs i).label
  | .t8, _, m, pub, w => ∀ j : Fin m, pub.outputCommitments j = w.outCommitment H j

def RCl.holds (H : Hashes) : RCl → RagequitPublic → RagequitWitness → Prop
  | .r1, pub, w => climb H.h2 (keystoreLeaf H pub.owner (nullifyingKeyHash H w.nullifyingKey)
      (authDigest H w.revocableKey)) w.keystorePath = pub.keystoreRoot
  | .r2, pub, w => pub.commitment = noteCommitment H (noteAddressHash H pub.owner w.secret)
      pub.tokenId pub.value w.metadata pub.label
  | .r3, pub, w => pub.nullifierHash = nullifierHash H w.nullifyingKey pub.commitment

/-- Deposit relation that keeps D1 unless `drop`. -/
def DMut (H : Hashes) (drop : Bool) (pub : DepositPublic) (w : DepositWitness) : Prop :=
  drop = false → pub.commitment = w.commitment H pub.tokenId pub.value

/-- Transact relation with every clause except `d`. -/
def TMut (H : Hashes) (d : Option TCl) (n m : ℕ) (pub : TransactPublic n m)
    (w : TransactWitness n m) : Prop :=
  ∀ c : TCl, some c ≠ d → c.holds H n m pub w

/-- Ragequit relation with every clause except `d`. -/
def RMut (H : Hashes) (d : Option RCl) (pub : RagequitPublic) (w : RagequitWitness) : Prop :=
  ∀ c : RCl, some c ≠ d → c.holds H pub w

/-! ### The mutants keep every other property -/

section Keeps

variable {H : Hashes}

theorem dmut_d1 : D1_DepositNote H (DMut H false) := fun _ _ h => h rfl

theorem tmut_t1 {d} (h : some TCl.t1 ≠ d) : T1_Authorised H (TMut H d) :=
  fun _ _ _ _ _ a => a .t1 h
theorem tmut_t2 {d} (h : some TCl.t2 ≠ d) : T2_NotesInState H (TMut H d) :=
  fun _ _ _ _ _ a => a .t2 h
theorem tmut_t3 {d} (h : some TCl.t3 ≠ d) : T3_LabelsApproved H (TMut H d) :=
  fun _ _ _ _ _ a => a .t3 h
theorem tmut_t4 {d} (h : some TCl.t4 ≠ d) : T4_Nullifiers H (TMut H d) :=
  fun _ _ _ _ _ a => a .t4 h
theorem tmut_t5 {d} (h : some TCl.t5 ≠ d) : T5_Conservation (TMut H d) :=
  fun _ _ _ _ _ a => a .t5 h
theorem tmut_t6 {d} (h : some TCl.t6 ≠ d) : T6_LabelFlow (TMut H d) :=
  fun _ _ _ _ _ a => a .t6 h
theorem tmut_t7 {d} (h : some TCl.t7 ≠ d) : T7_LabelsInherited (TMut H d) :=
  fun _ _ _ _ _ a => a .t7 h
theorem tmut_t8 {d} (h : some TCl.t8 ≠ d) : T8_OutputsWellFormed H (TMut H d) :=
  fun _ _ _ _ _ a => a .t8 h
theorem rmut_r1 {d} (h : some RCl.r1 ≠ d) : R1_Authorised H (RMut H d) := fun _ _ a => a .r1 h
theorem rmut_r2 {d} (h : some RCl.r2 ≠ d) : R2_NoteOpens H (RMut H d) := fun _ _ a => a .r2 h
theorem rmut_r3 {d} (h : some RCl.r3 ≠ d) : R3_Nullifier H (RMut H d) := fun _ _ a => a .r3 h

theorem tmut_none : TransactSound H (TMut H none) :=
  ⟨tmut_t1 (by simp), tmut_t2 (by simp), tmut_t3 (by simp), tmut_t4 (by simp), tmut_t5 (by simp),
    tmut_t6 (by simp), tmut_t7 (by simp), tmut_t8 (by simp)⟩

theorem rmut_none : RagequitSound H (RMut H none) :=
  ⟨rmut_r1 (by simp), rmut_r2 (by simp), rmut_r3 (by simp)⟩

end Keeps

/-! ## Executing a trace call by call -/

theorem executes_nil {H : Hashes} {nkOf : F → F} : Executes H nkOf [] := by
  intro pre c post h
  exact absurd h.symm (by simp)

theorem executes_snoc {H : Hashes} {nkOf : F → F} {init : List Call} {c : Call}
    (hi : Executes H nkOf init) (hc : CallChecks H nkOf init c) :
    Executes H nkOf (init ++ [c]) := by
  intro pre c' post h
  induction post using List.reverseRecOn with
  | nil =>
      obtain ⟨rfl, hcc⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at hcc
      exact hcc ▸ hc
  | append_singleton p x _ =>
      have h' : init ++ [c] = (pre ++ c' :: p) ++ [x] := by rw [h]; simp
      obtain ⟨hinit, -⟩ := List.append_inj' h' rfl
      exact hi pre c' p hinit

/-! ## The common pieces of the traces

One owner `11` with note secret `12`, nullifying key `13`, revocable key `14`; token `15`;
deposit secrets `16`, `17`; timestamps from `100`. The keystore holds the owner's leaf only. -/

def tok : F := 15
def ownerA : F := 11
def nkOfA : F → F := fun _ => LH.h1 13
def klA : List (F × F) := [(ownerA, authDigest LH 14)]
def ahA : F := noteAddressHash LH ownerA 12

/-- A deposit of `v` in token `tok` to the owner, with deposit secret `ds`. -/
def depW (ds : F) : DepositWitness := ⟨ahA, ds⟩
def depPub (ds v : F) : DepositPublic := ⟨(depW ds).commitment LH tok v, tok, v, 0⟩
def depLabel (ds v : F) : F := (depW ds).label LH tok v

/-- The owner's spent note: the deposit with secret `ds` and value `v`. -/
def inNote (ds v ts : F) : InputNote := ⟨12, v, tok, depLabel ds v, ts, [], []⟩

/-! ## Mutant T5: conservation dropped. P1 fails. -/

/-- Spend the deposit of 1 and pay out 5. -/
def wT5 : TransactWitness 1 1 :=
  { owner := ownerA, nullifyingKey := 13, revocableKey := 14, keystorePath := []
    inputs := fun _ => inNote 16 1 100
    outputs := fun _ => ⟨ahA, tok, 0, depLabel 16 1⟩ }

def pubT5 : TransactPublic 1 1 :=
  ⟨fun _ => nullifierHash LH 13 (wT5.inCommitment LH 0), fun _ => wT5.outCommitment LH 0,
    commitmentLeaf LH (depPub 16 1).commitment 100, wT5.ownerLeaf LH,
    labelHash LH (depLabel 16 1), 5, tok, 0⟩

def trT5 : List Call :=
  [Call.deposit (depPub 16 1) (depW 16) 100, Call.transact 1 1 pubT5 wT5 101 klA]

theorem trT5_executes : Executes LH nkOfA trT5 := by
  have h1 : Executes LH nkOfA [Call.deposit (depPub 16 1) (depW 16) 100] :=
    executes_snoc (init := []) executes_nil ⟨by simp [createdIn], by decide⟩
  refine executes_snoc (init := [Call.deposit (depPub 16 1) (depW 16) 100]) h1 ?_
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨[commitmentLeaf LH (depPub 16 1).commitment 100], ?_, ?_⟩,
    by decide +kernel, by decide, by decide +kernel⟩
  · simp [leavesOf, Call.leaves]
  · simp [imtRoot, pubT5]

theorem trT5_accepted :
    TraceAccepted (DMut LH false) (TMut LH (some .t5)) (RMut LH none) trT5 := by
  intro c hc
  simp only [trT5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact fun _ => rfl
  · intro cl hcl
    cases cl with
    | t1 => rfl
    | t2 => intro i; rfl
    | t3 => intro i; rfl
    | t4 => intro i; rfl
    | t5 => exact absurd rfl hcl
    | t6 =>
        intro τ ℓ
        simp only [TransactWitness.outSumL, TransactWitness.inSumL, Fin.sum_univ_one, wT5,
          inNote]
        split_ifs <;> simp
    | t7 => intro j; exact ⟨0, rfl⟩
    | t8 => intro j; rfl

theorem mut_T5 : ¬ P1_NoNetOutflow LH (DMut LH false) (TMut LH (some .t5)) (RMut LH none) := by
  intro h
  rcases h nkOfA trT5 trT5_executes trT5_accepted tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-! ## Helpers for longer traces -/

theorem executes_two {H : Hashes} {nkOf : F → F} {a b : Call}
    (ha : CallChecks H nkOf [] a) (hb : CallChecks H nkOf [a] b) : Executes H nkOf [a, b] :=
  executes_snoc (init := [a]) (executes_snoc (init := []) executes_nil ha) hb

theorem executes_three {H : Hashes} {nkOf : F → F} {a b c : Call}
    (ha : CallChecks H nkOf [] a) (hb : CallChecks H nkOf [a] b)
    (hc : CallChecks H nkOf [a, b] c) : Executes H nkOf [a, b, c] :=
  executes_snoc (init := [a, b]) (executes_two ha hb) hc

/-- The deposit of 1 with secret 16, and its state leaf at time 100. -/
def dep0 : Call := Call.deposit (depPub 16 1) (depW 16) 100
def leaf0 : F := commitmentLeaf LH (depPub 16 1).commitment 100
def labA : F := depLabel 16 1

theorem dep0_checks : CallChecks LH nkOfA [] dep0 := ⟨by simp [createdIn], by decide⟩

/-- A one-in one-out transact by the owner with nullifying key `nk`, spending note `x`,
creating a note of value `vo` at address hash `aho`, paying `amt` of `tok`; roots: the state leaf
`leaf0`, the owner's registered leaf, the label hash of `labA`. -/
def wSpend (nk : F) (x : InputNote) (aho vo : F) : TransactWitness 1 1 :=
  { owner := ownerA, nullifyingKey := nk, revocableKey := 14, keystorePath := []
    inputs := fun _ => x
    outputs := fun _ => ⟨aho, tok, vo, labA⟩ }

def regRoot : F := keystoreLeaf LH ownerA (LH.h1 13) (authDigest LH 14)

def pubSpend (nh : F) (w : TransactWitness 1 1) (amt : F) : TransactPublic 1 1 :=
  ⟨fun _ => nh, fun _ => w.outCommitment LH 0, leaf0, regRoot, labelHash LH labA, amt,
    if amt = 0 then 0 else tok, 0⟩

/-- A ragequit by the owner of commitment `c`, value `v`, label `labA`, nullifying key `nk`,
publishing spend identifier `nh`. -/
def rqPub (nh c v : F) : RagequitPublic := ⟨nh, c, regRoot, ownerA, v, tok, labA⟩
def rqW (nk : F) : RagequitWitness := ⟨12, METADATA_STANDARD, nk, 14, []⟩

/-- The deposit's own commitment. -/
def cm0 : F := (depPub 16 1).commitment

/-! ## Mutant D1: the deposit note is worth 5 while 1 was paid. P1 fails. -/

def depD1 : Call := Call.deposit ⟨(depW 16).commitment LH tok 5, tok, 1, 0⟩ (depW 16) 100
def cmD1 : F := (depW 16).commitment LH tok 5
def trD1 : List Call :=
  [depD1, Call.ragequit ⟨nullifierHash LH 13 cmD1, cmD1, regRoot, ownerA, 5, tok, depLabel 16 5⟩
    (rqW 13) 101 klA]

theorem mut_D1 : ¬ P1_NoNetOutflow LH (DMut LH true) (TMut LH none) (RMut LH none) := by
  intro h
  have hex : Executes LH nkOfA trD1 :=
    executes_two ⟨by simp [createdIn], by decide⟩
      ⟨by decide +kernel, by simp [spentIn, Call.spent, depD1], by decide, by decide,
        by decide +kernel⟩
  have hacc : TraceAccepted (DMut LH true) (TMut LH none) (RMut LH none) trD1 := by
    intro c hc
    simp only [trD1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact fun h => absurd h (by decide)
    · intro cl _; cases cl <;> rfl
  rcases h nkOfA trD1 hex hacc tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-! ## Mutant T1: a second spend with an unregistered nullifying key. P1 fails. -/

def wT1a : TransactWitness 1 1 := wSpend 13 (inNote 16 1 100) (noteAddressHash LH ownerA 20) 0
def wT1b : TransactWitness 1 1 := wSpend 18 (inNote 16 1 100) (noteAddressHash LH ownerA 21) 0
def trT1 : List Call :=
  [dep0, Call.transact 1 1 (pubSpend (nullifierHash LH 13 cm0) wT1a 1) wT1a 101 klA,
    Call.transact 1 1 (pubSpend (nullifierHash LH 18 cm0) wT1b 1) wT1b 102 klA]

theorem one_ne_zero_F : (1 : F) ≠ 0 := by decide
theorem ten_ne_zero_F : (10 : F) ≠ 0 := by decide

theorem spend_t5 (nk : F) (x : InputNote) (aho : F) (nh : F)
    (hx : x.token = tok) (hv : x.value = 1) :
    TCl.holds LH .t5 1 1 (pubSpend nh (wSpend nk x aho 0) 1) (wSpend nk x aho 0) := by
  intro τ
  simp only [TransactWitness.inSum, TransactWitness.outSum, Fin.sum_univ_one, wSpend, pubSpend,
    hx, hv, if_neg one_ne_zero_F]
  by_cases h : tok = τ <;> simp [h]

theorem spend_t6 (nk : F) (x : InputNote) (aho : F) (nh amt : F) :
    TCl.holds LH .t6 1 1 (pubSpend nh (wSpend nk x aho 0) amt) (wSpend nk x aho 0) := by
  intro τ ℓ
  simp only [TransactWitness.outSumL, TransactWitness.inSumL, Fin.sum_univ_one, wSpend]
  split_ifs <;> simp

theorem mut_T1 : ¬ P1_NoNetOutflow LH (DMut LH false) (TMut LH (some .t1)) (RMut LH none) := by
  intro h
  have hex : Executes LH nkOfA trT1 := by
    refine executes_three dep0_checks ?_ ?_
    · refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, ⟨[leaf0], by simp [leavesOf, Call.leaves, dep0, leaf0], ?_⟩,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
      simp [imtRoot, pubSpend]
    · refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, ⟨[leaf0], by simp [leavesOf, Call.leaves, dep0, leaf0], ?_⟩,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
      simp [imtRoot, pubSpend]
  have hacc : TraceAccepted (DMut LH false) (TMut LH (some .t1)) (RMut LH none) trT1 := by
    intro c hc
    simp only [trT1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact fun _ => rfl
    all_goals
      intro cl hcl
      cases cl with
      | t1 => first | rfl | exact absurd rfl hcl
      | t2 => intro i; rfl
      | t3 => intro i; rfl
      | t4 => intro i; rfl
      | t5 => exact spend_t5 _ _ _ _ rfl rfl
      | t6 => exact spend_t6 _ _ _ _ _
      | t7 => intro j; exact ⟨0, rfl⟩
      | t8 => intro j; rfl
  rcases h nkOfA trT1 hex hacc tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-! ## Mutant T2: spend a note of 10 that was never created. P1 fails. -/

def wT2 : TransactWitness 1 1 :=
  { wSpend 13 ⟨12, 10, tok, labA, 100, [], []⟩ (noteAddressHash LH ownerA 20) 0 with }
def trT2 : List Call :=
  [dep0, Call.transact 1 1
    (pubSpend (nullifierHash LH 13 (wT2.inCommitment LH 0)) wT2 10) wT2 101 klA]

theorem mut_T2 : ¬ P1_NoNetOutflow LH (DMut LH false) (TMut LH (some .t2)) (RMut LH none) := by
  intro h
  have hex : Executes LH nkOfA trT2 := by
    refine executes_two dep0_checks ?_
    refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ⟨[leaf0], by simp [leavesOf, Call.leaves, dep0, leaf0], ?_⟩,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
    simp [imtRoot, pubSpend]
  have hacc : TraceAccepted (DMut LH false) (TMut LH (some .t2)) (RMut LH none) trT2 := by
    intro c hc
    simp only [trT2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact fun _ => rfl
    · intro cl hcl
      cases cl with
      | t1 => rfl
      | t2 => exact absurd rfl hcl
      | t3 => intro i; rfl
      | t4 => intro i; rfl
      | t5 =>
          intro τ
          simp only [TransactWitness.inSum, TransactWitness.outSum, Fin.sum_univ_one, wT2,
            wSpend, pubSpend, if_neg ten_ne_zero_F]
          by_cases h : tok = τ <;> simp [h]
      | t6 => exact spend_t6 _ _ _ _ _
      | t7 => intro j; exact ⟨0, rfl⟩
      | t8 => intro j; rfl
  rcases h nkOfA trT2 hex hacc tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-! ## Mutant T4: spend one note twice under made-up spend identifiers. P1 fails. -/

def wT4a : TransactWitness 1 1 := wSpend 13 (inNote 16 1 100) (noteAddressHash LH ownerA 20) 0
def wT4b : TransactWitness 1 1 := wSpend 13 (inNote 16 1 100) (noteAddressHash LH ownerA 21) 0
def trT4 : List Call :=
  [dep0, Call.transact 1 1 (pubSpend 1000 wT4a 1) wT4a 101 klA,
    Call.transact 1 1 (pubSpend 1001 wT4b 1) wT4b 102 klA]

theorem mut_T4 : ¬ P1_NoNetOutflow LH (DMut LH false) (TMut LH (some .t4)) (RMut LH none) := by
  intro h
  have hex : Executes LH nkOfA trT4 := by
    refine executes_three dep0_checks ?_ ?_
    · refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, ⟨[leaf0], by simp [leavesOf, Call.leaves, dep0, leaf0], ?_⟩,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
      simp [imtRoot, pubSpend]
    · refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, ⟨[leaf0], by simp [leavesOf, Call.leaves, dep0, leaf0], ?_⟩,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
      simp [imtRoot, pubSpend]
  have hacc : TraceAccepted (DMut LH false) (TMut LH (some .t4)) (RMut LH none) trT4 := by
    intro c hc
    simp only [trT4, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact fun _ => rfl
    all_goals
      intro cl hcl
      cases cl with
      | t1 => rfl
      | t2 => intro i; rfl
      | t3 => intro i; rfl
      | t4 => exact absurd rfl hcl
      | t5 => exact spend_t5 _ _ _ _ rfl rfl
      | t6 => exact spend_t6 _ _ _ _ _
      | t7 => intro j; exact ⟨0, rfl⟩
      | t8 => intro j; rfl
  rcases h nkOfA trT4 hex hacc tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-! ## Mutant T8: the published new commitment is worth 10, the counted note 1; it is then
ragequit for 10. P1 fails. -/

def wT8 : TransactWitness 1 1 := wSpend 13 (inNote 16 1 100) (noteAddressHash LH ownerA 20) 1
def cmT8 : F := noteCommitment LH ahA tok 10 METADATA_STANDARD labA
def pubT8 : TransactPublic 1 1 :=
  ⟨fun _ => nullifierHash LH 13 cm0, fun _ => cmT8, leaf0, regRoot, labelHash LH labA, 0, 0, 0⟩
def trT8 : List Call :=
  [dep0, Call.transact 1 1 pubT8 wT8 101 klA,
    Call.ragequit (rqPub (nullifierHash LH 13 cmT8) cmT8 10) (rqW 13) 102 klA]

theorem mut_T8 : ¬ P1_NoNetOutflow LH (DMut LH false) (TMut LH (some .t8)) (RMut LH none) := by
  intro h
  have hex : Executes LH nkOfA trT8 := by
    refine executes_three dep0_checks ?_ ?_
    · refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, ⟨[leaf0], by simp [leavesOf, Call.leaves, dep0, leaf0], ?_⟩,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
      simp [imtRoot, pubT8]
    · exact ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hacc : TraceAccepted (DMut LH false) (TMut LH (some .t8)) (RMut LH none) trT8 := by
    intro c hc
    simp only [trT8, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact fun _ => rfl
    · intro cl hcl
      cases cl with
      | t1 => rfl
      | t2 => intro i; rfl
      | t3 => intro i; rfl
      | t4 => intro i; rfl
      | t5 =>
          intro τ
          simp only [TransactWitness.inSum, TransactWitness.outSum, Fin.sum_univ_one, wT8,
            wSpend, pubT8, inNote]
          by_cases h : tok = τ <;> simp [h]
      | t6 =>
          intro τ ℓ
          simp only [TransactWitness.outSumL, TransactWitness.inSumL, Fin.sum_univ_one, wT8,
            wSpend, inNote, labA]
          exact le_refl _
      | t7 => intro j; exact ⟨0, rfl⟩
      | t8 => exact absurd rfl hcl
    · intro cl _; cases cl <;> rfl
  rcases h nkOfA trT8 hex hacc tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-! ## Mutants R1, R2, R3: ragequit. P1 fails. -/

/-- R1 dropped: a second ragequit with an unregistered nullifying key. -/
def trR1 : List Call :=
  [dep0, Call.ragequit (rqPub (nullifierHash LH 13 cm0) cm0 1) (rqW 13) 101 klA,
    Call.ragequit (rqPub (nullifierHash LH 18 cm0) cm0 1) (rqW 18) 102 klA]

theorem mut_R1 : ¬ P1_NoNetOutflow LH (DMut LH false) (TMut LH none) (RMut LH (some .r1)) := by
  intro h
  have hex : Executes LH nkOfA trR1 :=
    executes_three dep0_checks
      ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hacc : TraceAccepted (DMut LH false) (TMut LH none) (RMut LH (some .r1)) trR1 := by
    intro c hc
    simp only [trR1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact fun _ => rfl
    all_goals
      intro cl hcl
      cases cl with
      | r1 => first | rfl | exact absurd rfl hcl
      | r2 => rfl
      | r3 => rfl
  rcases h nkOfA trR1 hex hacc tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-- R2 dropped: ragequit 5 out of a note of 1. -/
def trR2 : List Call :=
  [dep0, Call.ragequit (rqPub (nullifierHash LH 13 cm0) cm0 5) (rqW 13) 101 klA]

theorem mut_R2 : ¬ P1_NoNetOutflow LH (DMut LH false) (TMut LH none) (RMut LH (some .r2)) := by
  intro h
  have hex : Executes LH nkOfA trR2 :=
    executes_two dep0_checks
      ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hacc : TraceAccepted (DMut LH false) (TMut LH none) (RMut LH (some .r2)) trR2 := by
    intro c hc
    simp only [trR2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact fun _ => rfl
    · intro cl hcl
      cases cl with
      | r1 => rfl
      | r2 => exact absurd rfl hcl
      | r3 => rfl
  rcases h nkOfA trR2 hex hacc tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-- R3 dropped: ragequit one note twice under made-up spend identifiers. -/
def trR3 : List Call :=
  [dep0, Call.ragequit (rqPub 1000 cm0 1) (rqW 13) 101 klA,
    Call.ragequit (rqPub 1001 cm0 1) (rqW 13) 102 klA]

theorem mut_R3 : ¬ P1_NoNetOutflow LH (DMut LH false) (TMut LH none) (RMut LH (some .r3)) := by
  intro h
  have hex : Executes LH nkOfA trR3 :=
    executes_three dep0_checks
      ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hacc : TraceAccepted (DMut LH false) (TMut LH none) (RMut LH (some .r3)) trR3 := by
    intro c hc
    simp only [trR3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact fun _ => rfl
    all_goals
      intro cl hcl
      cases cl with
      | r1 => rfl
      | r2 => rfl
      | r3 => first | rfl | exact absurd rfl hcl
  rcases h nkOfA trR3 hex hacc tok with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

/-! ## Mutant T3: a transact charges a label outside the association set. P3 fails. -/

def wT3 : TransactWitness 1 1 := wSpend 13 (inNote 16 1 100) (noteAddressHash LH ownerA 20) 0
/-- The association-set root shown is that of the list `[labelHash 999]`, which does not
contain `labA`'s hash. -/
def pubT3 : TransactPublic 1 1 :=
  ⟨fun _ => nullifierHash LH 13 cm0, fun _ => wT3.outCommitment LH 0, leaf0, regRoot,
    labelHash LH 999, 1, tok, 0⟩

theorem mut_T3 : ¬ P3_ApprovedCharges LH (TMut LH (some .t3)) := by
  intro h
  have hacc : TMut LH (some .t3) 1 1 pubT3 wT3 := by
    intro cl hcl
    cases cl with
    | t1 => rfl
    | t2 => intro i; rfl
    | t3 => exact absurd rfl hcl
    | t4 => intro i; rfl
    | t5 =>
        intro τ
        simp only [TransactWitness.inSum, TransactWitness.outSum, Fin.sum_univ_one, wT3, wSpend,
          pubT3, inNote]
        by_cases h : tok = τ <;> simp [h]
    | t6 =>
        intro τ ℓ
        simp only [TransactWitness.outSumL, TransactWitness.inSumL, Fin.sum_univ_one, wT3,
          wSpend]
        split_ifs <;> simp
    | t7 => intro j; exact ⟨0, rfl⟩
    | t8 => intro j; rfl
  obtain ⟨i, _, hm⟩ := h 1 1 pubT3 wT3 (by decide) hacc tok labA (by decide +kernel)
  have := hm [labelHash LH 999] (by simp [imtRoot, pubT3])
  revert this
  fin_cases i
  unfold MemberOrBreak
  decide +kernel

/-! ## Mutant T6: value of two labels merged onto one, then exited under it. P2 fails. -/

theorem executes_four {H : Hashes} {nkOf : F → F} {a b c d : Call}
    (ha : CallChecks H nkOf [] a) (hb : CallChecks H nkOf [a] b)
    (hc : CallChecks H nkOf [a, b] c) (hd : CallChecks H nkOf [a, b, c] d) :
    Executes H nkOf [a, b, c, d] :=
  executes_snoc (init := [a, b, c]) (executes_three ha hb hc) hd

def dep1 : Call := Call.deposit (depPub 17 1) (depW 17) 101
def leaf1 : F := commitmentLeaf LH (depPub 17 1).commitment 101
def labB : F := depLabel 17 1

/-- The two spent notes: the deposits with secrets 16 (label A) and 17 (label B), with their
paths in the two-leaf state tree and the two-leaf association set. -/
def in0 : InputNote := ⟨12, 1, tok, labA, 100, [⟨leaf1, true⟩], [⟨labelHash LH labB, true⟩]⟩
def in1 : InputNote := ⟨12, 1, tok, labB, 101, [⟨leaf0, false⟩], [⟨labelHash LH labA, false⟩]⟩

/-- Spend both deposits (labels A and B, 1 each) into one note of 2 under label A. -/
def wT6 : TransactWitness 2 1 :=
  { owner := ownerA, nullifyingKey := 13, revocableKey := 14, keystorePath := []
    inputs := ![in0, in1]
    outputs := fun _ => ⟨noteAddressHash LH ownerA 20, tok, 2, labA⟩ }

def cmT6 : F := wT6.outCommitment LH 0

def pubT6 : TransactPublic 2 1 :=
  ⟨fun i => nullifierHash LH 13 (wT6.inCommitment LH i), fun _ => cmT6, LH.h2 leaf0 leaf1,
    regRoot, LH.h2 (labelHash LH labA) (labelHash LH labB), 0, 0, 0⟩

def trT6 : List Call :=
  [dep0, dep1, Call.transact 2 1 pubT6 wT6 102 klA,
    Call.ragequit ⟨nullifierHash LH 13 cmT6, cmT6, regRoot, ownerA, 2, tok, labA⟩
      ⟨20, METADATA_STANDARD, 13, 14, []⟩ 103 klA]

theorem mut_T6 : ¬ P2_PerLabel LH (DMut LH false) (TMut LH (some .t6)) (RMut LH none) := by
  intro h
  have hex : Executes LH nkOfA trT6 := by
    refine executes_four dep0_checks ⟨by decide +kernel, by decide⟩ ?_
      ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩
    refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ⟨[leaf0, leaf1], by simp [leavesOf, Call.leaves, dep0, dep1, leaf0,
        leaf1], by decide +kernel⟩, by decide +kernel, by decide, by decide +kernel⟩
  have hacc : TraceAccepted (DMut LH false) (TMut LH (some .t6)) (RMut LH none) trT6 := by
    intro c hc
    simp only [trT6, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact fun _ => rfl
    · exact fun _ => rfl
    · intro cl hcl
      cases cl with
      | t1 => rfl
      | t2 => intro i; fin_cases i <;> rfl
      | t3 => intro i; fin_cases i <;> rfl
      | t4 => intro i; rfl
      | t5 =>
          intro τ
          simp only [TransactWitness.inSum, TransactWitness.outSum, Fin.sum_univ_two,
            Fin.sum_univ_one, wT6, pubT6, in0, in1, Matrix.cons_val_zero, Matrix.cons_val_one]
          by_cases h : tok = τ
          · subst h; simp; decide
          · simp [h]
      | t6 => exact absurd rfl hcl
      | t7 => intro j; exact ⟨0, rfl⟩
      | t8 => intro j; rfl
    · intro cl _; cases cl <;> rfl
  rcases h nkOfA trT6 hex hacc tok labA with hle | hb
  · revert hle; decide +kernel
  · revert hb; unfold Break; decide +kernel

end Mutants

end PPStatement
