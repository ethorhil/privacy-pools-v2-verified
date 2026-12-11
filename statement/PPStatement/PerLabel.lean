import PPStatement.ConservationProof

/-!
# Per label: P2 and P3

**P2.** Over any trace the pool executes, for every token and label, the value charged to that
label is at most the value deposited under it, unless a named hash event of `Break` happened.
A transact charges each label what its spent notes lose under it, `inSumL - outSumL` (T6 makes
this exact; T5 makes the charges of one transact sum to its payout). A ragequit charges its
public label. A deposit's label is the one its witness derives (D1). Proved for every hash
(`p2_fromProperties`). With X2 and K3 at most one deposit carries a given label, so this is
"no deposit is charged more than its own value".

**P3.** A transact charges only labels whose hash reaches the association-set root it showed:
for every list `A` behind that root, the label's hash is a leaf of `A`, or a named event of
`MemberOrBreak` happened (assumption S2). So value under a label the ASP never approved, or has
removed, leaves the pool only by ragequit. Proved from T3 (`p3_fromProperties`).
-/

namespace PPStatement

open scoped BigOperators

/-! ## P2 -/

/-- What a call charges to token `τ`, label `ℓ`. -/
def Call.charged (τ ℓ : F) : Call → ℕ
  | .deposit .. => 0
  | .transact _ _ _ w _ _ => w.inSumL τ ℓ - w.outSumL τ ℓ
  | .ragequit pub _ _ _ => if pub.tokenId = τ ∧ pub.label = ℓ then pub.value.val else 0

/-- What a call deposits under token `τ`, label `ℓ`: a deposit's value under the label its witness
derives, `Poseidon(precommitment, depositSecret)` (D1). -/
def Call.deposited (H : Hashes) (τ ℓ : F) : Call → ℕ
  | .deposit pub w _ =>
      if pub.tokenId = τ ∧ w.label H pub.tokenId pub.value = ℓ then pub.value.val else 0
  | _ => 0

def chargedTo (tr : List Call) (τ ℓ : F) : ℕ := (tr.map (Call.charged τ ℓ)).sum
def depositedUnder (H : Hashes) (tr : List Call) (τ ℓ : F) : ℕ :=
  (tr.map (Call.deposited H τ ℓ)).sum

/-- P2. **No label is charged more than was deposited under it**, per token, over any executed
trace, unless a named hash event happened. -/
def P2_PerLabel (H : Hashes) (DAccepts : DepositPublic → DepositWitness → Prop)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)
    (RAccepts : RagequitPublic → RagequitWitness → Prop) : Prop :=
  ∀ (nkOf : F → F) (tr : List Call), Executes H nkOf tr →
    TraceAccepted DAccepts TAccepts RAccepts tr →
    ∀ τ ℓ : F, chargedTo tr τ ℓ ≤ depositedUnder H tr τ ℓ ∨ Break H nkOf tr

/-- P2 from the single-proof properties, for every relation. -/
def P2_FromProperties (H : Hashes) : Prop :=
  ∀ (DAccepts : DepositPublic → DepositWitness → Prop)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)
    (RAccepts : RagequitPublic → RagequitWitness → Prop),
    D1_DepositNote H DAccepts → TransactSound H TAccepts → RagequitSound H RAccepts →
    P2_PerLabel H DAccepts TAccepts RAccepts

section P2Proof

variable {H : Hashes}

theorem call_identity_label {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop}
    (h6 : T6_LabelFlow TAccepts) (c : Call) (hsz : c.SizeOk)
    (hacc : c.Accepted DAccepts TAccepts RAccepts) (τ ℓ : F) :
    c.charged τ ℓ + ((c.createdEntries H).map (labVal τ ℓ)).sum =
      ((c.spendRecs H).map (fun r => labVal τ ℓ r.2)).sum + c.deposited H τ ℓ := by
  cases c with
  | deposit pub w ts =>
      simp [Call.charged, Call.deposited, Call.createdEntries, Call.spendRecs, labVal]
  | transact n m pub w ts kl =>
      have e := h6 n m pub w hsz hacc τ ℓ
      simp only [TransactWitness.inSumL, TransactWitness.outSumL] at e
      simp only [Call.charged, Call.deposited, Call.createdEntries, Call.spendRecs,
        TransactWitness.inSumL, TransactWitness.outSumL, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, labVal]
      omega
  | ragequit pub w ts kl =>
      simp [Call.charged, Call.deposited, Call.createdEntries, Call.spendRecs, labVal]

theorem trace_identity_label {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop}
    (h6 : T6_LabelFlow TAccepts) (τ ℓ : F) :
    ∀ tr : List Call, (∀ c ∈ tr, c.SizeOk) → TraceAccepted DAccepts TAccepts RAccepts tr →
      chargedTo tr τ ℓ + ((createdEntries H tr).map (labVal τ ℓ)).sum =
        ((spendRecs H tr).map (fun r => labVal τ ℓ r.2)).sum + depositedUnder H tr τ ℓ
  | [], _, _ => by simp [chargedTo, depositedUnder, createdEntries, spendRecs]
  | c :: rest, hsz, hacc => by
      have hc := call_identity_label (H := H) h6 c (hsz c (List.mem_cons_self ..))
        (accepted_of_mem hacc (List.mem_cons_self ..)) τ ℓ
      have hr := trace_identity_label h6 τ ℓ rest
        (fun c' hc' => hsz c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hacc c' (List.mem_cons_of_mem _ hc'))
      simp only [chargedTo, depositedUnder, createdEntries, spendRecs, flatMap_cons',
        List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hc hr ⊢
      omega

end P2Proof

theorem p2_fromProperties (H : Hashes) : P2_FromProperties H := by
  intro DAccepts TAccepts RAccepts hd1 hT hR nkOf tr hex hacc τ ℓ
  by_cases hb : Break H nkOf tr
  · exact Or.inr hb
  left
  have hi := inj_of_not_break hb
  have hid := trace_identity_label (H := H) hT.t6 τ ℓ tr
    (fun c hc => sizeOk_of_executes hex hc) hacc
  have hsp := subperm_map_sum_le (labVal τ ℓ) (spent_subperm hd1 hT hR hex hacc hi)
  rw [List.map_map] at hsp
  have : ((spendRecs H tr).map (fun r => labVal τ ℓ r.2)) =
      ((spendRecs H tr).map (labVal τ ℓ ∘ Prod.snd)) := rfl
  rw [this] at hid
  omega

/-! ## P3 -/

/-- P3. **A transact charges only approved labels.** If a transact charges token `τ`, label `ℓ`
anything, then one of its spent notes has label `ℓ`, and for every leaf list `A` whose root is the
association-set root the proof showed, the hash of `ℓ` is a leaf of `A` or a named event of
`MemberOrBreak` happened (S2). -/
def P3_ApprovedCharges (H : Hashes)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop) : Prop :=
  ∀ n m (pub : TransactPublic n m) (w : TransactWitness n m), DeployedSize n m →
    TAccepts n m pub w → ∀ τ ℓ : F, 0 < w.inSumL τ ℓ - w.outSumL τ ℓ →
      ∃ i : Fin n, (w.inputs i).label = ℓ ∧
        ∀ A : List F, imtRoot H.h2 A = some pub.aspRoot →
          MemberOrBreak H.h2 A (labelHash H ℓ) (w.inputs i).aspPath

theorem p3_fromProperties (H : Hashes)
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    (h3 : T3_LabelsApproved H TAccepts) : P3_ApprovedCharges H TAccepts := by
  intro n m pub w hs ha τ ℓ hpos
  have hin : w.inSumL τ ℓ ≠ 0 := by omega
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hin
  have hl : (w.inputs i).label = ℓ := by
    by_contra hne
    exact hi (by simp [hne])
  refine ⟨i, hl, fun A hA => ?_⟩
  have := h3 n m pub w hs ha i
  rw [hl] at this
  exact membershipSound H.h2 A _ _ _ hA this

end PPStatement
