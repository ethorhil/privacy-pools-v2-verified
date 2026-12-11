import PPStatement.Conservation

/-!
# P1, proved

`p1_fromProperties : P1_FromProperties H` for every hash `H`: over any trace the pool executes,
with D1, T1, T2, T4, T5, T8, R1, R2, R3 for the relations, for every token the pool pays out at
most what was paid in, or two different hash computations named by the trace collide (`Break`).

The proof, in two parts:
1. **Bookkeeping identity** (`trace_identity`). Per call, paid out + value created = value spent +
   paid in, per token: for a deposit and a ragequit by definition, for a transact by T5. Summed:
   `paidOut + Created = Consumed + paidIn`.
2. **Every spend consumes its own created note** (`spent_subperm`). Without a `Break`, the list of
   spends (commitment, token, value) has no repeats and each is a created entry, so it is a
   sub-multiset of the created entries and `Consumed ≤ Created`. No repeats: two spends of one
   commitment publish one spend identifier (the openings name one owner; the keystore gives the
   owner's one key hash; T4/R3), and the pool's spent set has no repeats (`Executes`).

Not used: T3, T6, T7 (the ASP and labels); K3 (fresh commitments); the token checks.
-/

namespace PPStatement

open scoped BigOperators

/-! ## Entries -/

/-- A note as the bookkeeping sees it: commitment, token, value, label. -/
structure NoteEntry where
  cm : F
  token : F
  value : F
  label : F

/-- The notes a call creates, by their creation openings (D1, T8). -/
def Call.createdEntries (H : Hashes) : Call → List NoteEntry
  | .deposit pub w _ => [⟨pub.commitment, pub.tokenId, pub.value, w.label H pub.tokenId pub.value⟩]
  | .transact _ _ pub w _ _ =>
      List.ofFn fun j =>
        ⟨pub.outputCommitments j, (w.outputs j).token, (w.outputs j).value, (w.outputs j).label⟩
  | .ragequit .. => []

/-- (spend identifier, note) of each note a call spends, by its spend opening (T2, R2). -/
def Call.spendRecs (H : Hashes) : Call → List (F × NoteEntry)
  | .deposit .. => []
  | .transact _ _ pub w _ _ =>
      List.ofFn fun i =>
        (pub.nullifierHashes i,
          ⟨w.inCommitment H i, (w.inputs i).token, (w.inputs i).value, (w.inputs i).label⟩)
  | .ragequit pub _ _ _ =>
      [(pub.nullifierHash, ⟨pub.commitment, pub.tokenId, pub.value, pub.label⟩)]

/-- The value of a note in token `τ`. -/
def tokVal (τ : F) (e : NoteEntry) : ℕ := if e.token = τ then e.value.val else 0

/-- The value of a note in token `τ` under label `ℓ`. -/
def labVal (τ ℓ : F) (e : NoteEntry) : ℕ :=
  if e.token = τ ∧ e.label = ℓ then e.value.val else 0

def createdEntries (H : Hashes) (tr : List Call) : List NoteEntry :=
  tr.flatMap (Call.createdEntries H)
def spendRecs (H : Hashes) (tr : List Call) : List (F × NoteEntry) := tr.flatMap (Call.spendRecs H)

/-! ## Small list facts -/

theorem subperm_sum_le {l₁ l₂ : List ℕ} (h : l₁.Subperm l₂) : l₁.sum ≤ l₂.sum := by
  obtain ⟨l, hp, hs⟩ := h
  rw [← hp.sum_eq]
  exact hs.sum_le_sum (fun _ _ => Nat.zero_le _)

theorem subperm_map_sum_le {α : Type} (f : α → ℕ) {l₁ l₂ : List α} (h : l₁.Subperm l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  obtain ⟨l, hp, hs⟩ := h
  rw [← (hp.map f).sum_eq]
  exact (hs.map f).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem flatMap_cons' {α β : Type} (f : α → List β) (a : α) (l : List α) :
    (a :: l).flatMap f = f a ++ l.flatMap f := by
  simp [List.flatMap]

/-! ## Part 1: the bookkeeping identity -/

section Identity

variable {H : Hashes}

/-- The acceptance a trace gives one of its calls. -/
def Call.Accepted (DAccepts : DepositPublic → DepositWitness → Prop)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)
    (RAccepts : RagequitPublic → RagequitWitness → Prop) : Call → Prop
  | .deposit pub w _ => DAccepts pub w
  | .transact n m pub w _ _ => TAccepts n m pub w
  | .ragequit pub w _ _ => RAccepts pub w

theorem accepted_of_mem {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop} {tr : List Call}
    (h : TraceAccepted DAccepts TAccepts RAccepts tr) {c : Call} (hc : c ∈ tr) :
    c.Accepted DAccepts TAccepts RAccepts := by
  have := h c hc
  cases c <;> exact this

/-- A transact call is of a deployed size. -/
def Call.SizeOk : Call → Prop
  | .transact n m _ _ _ _ => DeployedSize n m
  | _ => True

theorem sizeOk_of_executes {nkOf : F → F} {tr : List Call} (hex : Executes H nkOf tr)
    {c : Call} (hc : c ∈ tr) : c.SizeOk := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hc
  have hchk := hex pre c post rfl
  cases c with
  | transact n m pub w ts kl => exact hchk.1
  | deposit => trivial
  | ragequit => trivial

theorem call_identity {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop}
    (h5 : T5_Conservation TAccepts) (c : Call) (hsz : c.SizeOk)
    (hacc : c.Accepted DAccepts TAccepts RAccepts) (τ : F) :
    c.paidOut τ + ((c.createdEntries H).map (tokVal τ)).sum =
      ((c.spendRecs H).map (fun r => tokVal τ r.2)).sum + c.paidIn τ := by
  cases c with
  | deposit pub w ts =>
      simp [Call.paidOut, Call.paidIn, Call.createdEntries, Call.spendRecs, tokVal]
  | transact n m pub w ts kl =>
      have e := h5 n m pub w hsz hacc τ
      simp only [TransactWitness.inSum, TransactWitness.outSum] at e
      simp only [Call.paidOut, Call.paidIn, Call.createdEntries, Call.spendRecs, List.map_ofFn,
        List.sum_ofFn, Function.comp_def, tokVal]
      omega
  | ragequit pub w ts kl =>
      simp [Call.paidOut, Call.paidIn, Call.createdEntries, Call.spendRecs, tokVal]

/-- Paid out + created = spent + paid in, per token, over a whole trace. -/
theorem trace_identity {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop}
    (h5 : T5_Conservation TAccepts) (τ : F) :
    ∀ tr : List Call, (∀ c ∈ tr, c.SizeOk) → TraceAccepted DAccepts TAccepts RAccepts tr →
      paidOut tr τ + ((createdEntries H tr).map (tokVal τ)).sum =
        ((spendRecs H tr).map (fun r => tokVal τ r.2)).sum + paidIn tr τ
  | [], _, _ => by simp [paidOut, paidIn, createdEntries, spendRecs]
  | c :: rest, hsz, hacc => by
      have hc := call_identity (H := H) h5 c (hsz c (List.mem_cons_self ..))
        (accepted_of_mem hacc (List.mem_cons_self ..)) τ
      have hr := trace_identity h5 τ rest (fun c' hc' => hsz c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hacc c' (List.mem_cons_of_mem _ hc'))
      simp only [paidOut, paidIn, createdEntries, spendRecs, flatMap_cons', List.map_append,
        List.sum_append, List.map_cons, List.sum_cons] at hc hr ⊢
      omega

end Identity

/-! ## Part 2: every spend consumes its own created note -/

section Spends

variable {H : Hashes}

/-- No two different named computations collide. -/
def Inj (H : Hashes) (calls : List HCall) : Prop :=
  ∀ p ∈ calls, ∀ q ∈ calls, p.out H = q.out H → p = q

theorem inj_of_not_break {nkOf : F → F} {tr : List Call} (hb : ¬ Break H nkOf tr) :
    Inj H (traceCalls H nkOf tr) := by
  intro p hp q hq heq
  by_contra hne
  exact hb ⟨p, hp, q, hq, hne, heq⟩

/-- Membership without a path format, read through `Inj`: a three-input leaf whose path reaches the
root of a tree of three-input leaves is a leaf of that tree. -/
theorem member_of_inj {calls : List HCall} (hi : Inj H calls) (L : List F) (x R : F)
    (path : List (Step F)) (hR : imtRoot H.h2 L = some R) (hc : climb H.h2 x path = R)
    (hx : ∃ a b d, HCall.c3 a b d ∈ calls ∧ x = H.h3 a b d)
    (hpath : ∀ p ∈ pathPairs H.h2 x path, HCall.c2 p.1 p.2 ∈ calls)
    (htree : ∀ q ∈ imtPairs H.h2 L, HCall.c2 q.1 q.2 ∈ calls)
    (hleaves : ∀ y ∈ L, ∃ a b d, HCall.c3 a b d ∈ calls ∧ y = H.h3 a b d) : x ∈ L := by
  obtain ⟨a, b, d, hxc, rfl⟩ := hx
  rcases membershipSound H.h2 L _ R path hR hc with hm | ⟨q, hq, hqx⟩ | ⟨p, hp, hpL⟩ |
      ⟨p, hp, q, hq, hne, heq⟩
  · exact hm
  · exact absurd (hi _ (htree q hq) _ hxc hqx) (by simp)
  · obtain ⟨a', b', d', hc', hy⟩ := hleaves _ hpL
    exact absurd (hi _ (hpath p hp) _ hc' hy) (by simp)
  · have := hi _ (hpath p hp) _ (htree q hq) heq
    simp only [HCall.c2.injEq] at this
    exact absurd (Prod.ext this.1 this.2) hne

/-- The keystore step: an owner leaf that reaches the root of a keystore whose leaves carry the
registered key hashes has the registered key hash. -/
theorem keystore_key {calls : List HCall} (hi : Inj H calls) (nkOf : F → F) (owner nk rk R : F)
    (path : List (Step F)) (kl : List (F × F))
    (hsub : keystoreCalls H nkOf owner nk rk path kl ⊆ calls)
    (hc : climb H.h2 (keystoreLeaf H owner (nullifyingKeyHash H nk) (authDigest H rk)) path = R)
    (hR : imtRoot H.h2 (kl.map (ksLeaf H nkOf)) = some R) : H.h1 nk = nkOf owner := by
  have hown : HCall.c3 owner (H.h1 nk) (authDigest H rk) ∈ calls :=
    hsub (by simp [keystoreCalls])
  have hmem := member_of_inj hi _ _ R path hR hc
    ⟨owner, H.h1 nk, authDigest H rk, hown, rfl⟩
    (fun p hp => hsub (by
      simp only [keystoreCalls, pairCalls, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩))))
    (fun q hq => hsub (by
      simp only [keystoreCalls, pairCalls, List.mem_append, List.mem_map]
      exact Or.inr ⟨q, hq, rfl⟩))
    (fun y hy => by
      obtain ⟨ad, had, rfl⟩ := List.mem_map.1 hy
      exact ⟨ad.1, nkOf ad.1, ad.2, hsub (by
        simp only [keystoreCalls, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨ad, had, rfl⟩)), rfl⟩)
  obtain ⟨ad, had, hy⟩ := List.mem_map.1 hmem
  have hk : HCall.c3 ad.1 (nkOf ad.1) ad.2 ∈ calls := hsub (by
    simp only [keystoreCalls, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨ad, had, rfl⟩))
  have := hi _ hk _ hown hy
  simp only [HCall.c3.injEq] at this
  rw [← this.1]; exact this.2.1.symm

/-- Two openings of one commitment, both named, are the same opening. -/
theorem opening_eq {calls : List HCall} (hi : Inj H calls) {ah τ v md ℓ ah' τ' v' md' ℓ' : F}
    (h4 : HCall.c4 ah τ v md ∈ calls) (h2 : HCall.c2 (H.h4 ah τ v md) ℓ ∈ calls)
    (h4' : HCall.c4 ah' τ' v' md' ∈ calls) (h2' : HCall.c2 (H.h4 ah' τ' v' md') ℓ' ∈ calls)
    (he : H.h2 (H.h4 ah τ v md) ℓ = H.h2 (H.h4 ah' τ' v' md') ℓ') :
    ah = ah' ∧ τ = τ' ∧ v = v' ∧ md = md' ∧ ℓ = ℓ' := by
  have e2 := hi _ h2 _ h2' he
  simp only [HCall.c2.injEq] at e2
  have e4 := hi _ h4 _ h4' e2.1
  simp only [HCall.c4.injEq] at e4
  exact ⟨e4.1, e4.2.1, e4.2.2.1, e4.2.2.2, e2.2⟩

theorem calls_of_mem {nkOf : F → F} {tr : List Call} {c : Call} (hc : c ∈ tr) :
    c.hashCalls H nkOf ⊆ traceCalls H nkOf tr :=
  fun _ hx => List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hx⟩)

theorem tree_calls {nkOf : F → F} {tr : List Call} {S : List F} (hS : S <+: leavesOf H tr)
    {q : F × F} (hq : q ∈ imtPairs H.h2 S) : HCall.c2 q.1 q.2 ∈ traceCalls H nkOf tr := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨S.length, ?_, ?_⟩)
  · exact List.mem_range.2 (Nat.lt_succ_of_le hS.length_le)
  · rw [← List.prefix_iff_eq_take.1 hS]
    exact List.mem_map.2 ⟨q, hq, rfl⟩

theorem tags_ne : COMMITMENT_LEAF_TAG ≠ NULLIFIER_LEAF_TAG := by
  unfold COMMITMENT_LEAF_TAG NULLIFIER_LEAF_TAG
  decide

/-- Every state leaf is a named three-input computation: a commitment leaf of a created
commitment, or a nullifier leaf. -/
theorem leaf_info {nkOf : F → F} {tr : List Call} {y : F} (hy : y ∈ leavesOf H tr) :
    ∃ a b d, HCall.c3 a b d ∈ traceCalls H nkOf tr ∧ y = H.h3 a b d ∧
      ((a = COMMITMENT_LEAF_TAG ∧ b ∈ createdIn tr) ∨ a = NULLIFIER_LEAF_TAG) := by
  obtain ⟨c, hc, hyc⟩ := List.mem_flatMap.1 hy
  have hsub := calls_of_mem (H := H) (nkOf := nkOf) hc
  have hcr : ∀ b ∈ c.created, b ∈ createdIn tr := fun b hb => List.mem_flatMap.2 ⟨c, hc, hb⟩
  cases c with
  | deposit pub w ts =>
      simp only [Call.leaves, List.mem_singleton] at hyc
      subst hyc
      exact ⟨_, _, _, hsub (by simp [Call.hashCalls]), rfl,
        Or.inl ⟨rfl, hcr _ (by simp [Call.created])⟩⟩
  | transact n m pub w ts kl =>
      simp only [Call.leaves, List.mem_append, List.mem_map, List.mem_ofFn] at hyc
      rcases hyc with ⟨c', ⟨j, rfl⟩, rfl⟩ | ⟨nh, ⟨i, rfl⟩, rfl⟩
      · refine ⟨_, _, _, hsub ?_, rfl, Or.inl ⟨rfl, hcr _ ?_⟩⟩
        · simp only [Call.hashCalls, List.mem_append, List.mem_map, List.mem_ofFn]
          exact Or.inl (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
        · simp only [Call.created, List.mem_ofFn]; exact ⟨j, rfl⟩
      · refine ⟨_, _, _, hsub ?_, rfl, Or.inr rfl⟩
        simp only [Call.hashCalls, List.mem_append, List.mem_map, List.mem_ofFn]
        exact Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩
  | ragequit pub w ts kl =>
      simp only [Call.leaves, List.mem_singleton] at hyc
      subst hyc
      exact ⟨_, _, _, hsub (by simp [Call.hashCalls]), rfl, Or.inr rfl⟩

/-- The state step: a commitment leaf that reaches a root the pool had is the leaf of a created
commitment. -/
theorem state_created {nkOf : F → F} {tr : List Call} (hi : Inj H (traceCalls H nkOf tr))
    {S : List F} (hS : S <+: leavesOf H tr) {R c t : F} (hR : imtRoot H.h2 S = some R)
    (path : List (Step F)) (hc : climb H.h2 (commitmentLeaf H c t) path = R)
    (hx : HCall.c3 COMMITMENT_LEAF_TAG c t ∈ traceCalls H nkOf tr)
    (hpath : ∀ p ∈ pathPairs H.h2 (commitmentLeaf H c t) path,
      HCall.c2 p.1 p.2 ∈ traceCalls H nkOf tr) :
    c ∈ createdIn tr := by
  have hmem := member_of_inj hi S _ R path hR hc ⟨_, _, _, hx, rfl⟩ hpath
    (fun q hq => tree_calls hS hq)
    (fun y hy => by
      obtain ⟨a, b, d, h, e, _⟩ := leaf_info (nkOf := nkOf) (hS.subset hy)
      exact ⟨a, b, d, h, e⟩)
  obtain ⟨a, b, d, h, e, hcase⟩ := leaf_info (nkOf := nkOf) (hS.subset hmem)
  have := hi _ hx _ h e
  simp only [HCall.c3.injEq] at this
  obtain ⟨ha, hb, _⟩ := this
  rcases hcase with ⟨_, hbc⟩ | hn
  · exact hb ▸ hbc
  · exact absurd (ha.trans hn) tags_ne

theorem createdIn_eq {H : Hashes} (tr : List Call) : createdIn tr = (createdEntries H tr).map NoteEntry.cm := by
  induction tr with
  | nil => rfl
  | cons c rest ih =>
      simp only [createdIn, createdEntries, flatMap_cons', List.map_append] at ih ⊢
      rw [ih]
      congr 1
      cases c <;> simp [Call.created, Call.createdEntries, List.map_ofFn, Function.comp_def]

theorem spentIn_eq (tr : List Call) : spentIn tr = (spendRecs H tr).map Prod.fst := by
  induction tr with
  | nil => rfl
  | cons c rest ih =>
      simp only [spentIn, spendRecs, flatMap_cons', List.map_append] at ih ⊢
      rw [ih]
      congr 1
      cases c <;> simp [Call.spent, Call.spendRecs, List.map_ofFn, Function.comp_def]

/-- The pool's spent set never repeats. -/
theorem spent_nodup {nkOf : F → F} : ∀ tr : List Call, Executes H nkOf tr → (spentIn tr).Nodup := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _; exact List.nodup_nil
  | append_singleton init c ih =>
      intro hex
      have hinit : Executes H nkOf init := fun pre c' post h =>
        hex pre c' (post ++ [c]) (by rw [h]; simp)
      have hc : CallChecks H nkOf init c := hex init c [] rfl
      have hspent : spentIn (init ++ [c]) = spentIn init ++ c.spent := by
        simp [spentIn, List.flatMap_append]
      rw [hspent, List.nodup_append]
      refine ⟨ih hinit, ?_, ?_⟩
      · cases c with
        | deposit => exact List.nodup_nil
        | transact n m pub w ts kl => exact hc.2.2.2.1
        | ragequit => exact List.nodup_singleton _
      · intro a ha b hb hab
        subst hab
        cases c with
        | deposit => simp [Call.spent] at hb
        | transact n m pub w ts kl =>
            simp only [Call.spent, List.mem_ofFn] at hb
            obtain ⟨i, rfl⟩ := hb
            exact hc.2.2.2.2.1 i ha
        | ragequit pub w ts kl =>
            simp only [Call.spent, List.mem_singleton] at hb
            subst hb
            exact hc.2.1 ha

/-- The facts about one spend that part 2 needs. -/
def SpendGood (H : Hashes) (nkOf : F → F) (tr : List Call) (r : F × NoteEntry) : Prop :=
  r.2 ∈ createdEntries H tr ∧
  ∃ owner nk s md, r.1 = H.h2 nk r.2.cm ∧ H.h1 nk = nkOf owner ∧
    HCall.c1 nk ∈ traceCalls H nkOf tr ∧ HCall.c2 owner s ∈ traceCalls H nkOf tr ∧
    HCall.c4 (H.h2 owner s) r.2.token r.2.value md ∈ traceCalls H nkOf tr ∧
    HCall.c2 (H.h4 (H.h2 owner s) r.2.token r.2.value md) r.2.label ∈ traceCalls H nkOf tr ∧
    r.2.cm = H.h2 (H.h4 (H.h2 owner s) r.2.token r.2.value md) r.2.label

/-- Every created entry has a named creation opening. -/
theorem created_opens {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop} {nkOf : F → F} {tr : List Call}
    (hd1 : D1_DepositNote H DAccepts) (ht8 : T8_OutputsWellFormed H TAccepts)
    (hacc : TraceAccepted DAccepts TAccepts RAccepts tr) (hsz : ∀ c ∈ tr, c.SizeOk) {e : NoteEntry}
    (he : e ∈ createdEntries H tr) :
    ∃ ah md, HCall.c4 ah e.token e.value md ∈ traceCalls H nkOf tr ∧
      HCall.c2 (H.h4 ah e.token e.value md) e.label ∈ traceCalls H nkOf tr ∧
      e.cm = H.h2 (H.h4 ah e.token e.value md) e.label := by
  obtain ⟨c, hc, hec⟩ := List.mem_flatMap.1 he
  have hsub := calls_of_mem (H := H) (nkOf := nkOf) hc
  have ha := accepted_of_mem hacc hc
  cases c with
  | deposit pub w ts =>
      simp only [Call.createdEntries, List.mem_singleton] at hec
      subst hec
      refine ⟨w.addrHash, METADATA_STANDARD,
        hsub (by simp [Call.hashCalls]), hsub (by simp [Call.hashCalls, DepositWitness.pre,
          precommitment]), ?_⟩
      exact hd1 pub w ha
  | transact n m pub w ts kl =>
      simp only [Call.createdEntries, List.mem_ofFn] at hec
      obtain ⟨j, rfl⟩ := hec
      refine ⟨(w.outputs j).addrHash, METADATA_STANDARD, hsub ?_,
        hsub ?_, ht8 n m pub w (hsz _ hc) ha j⟩
      · simp only [Call.hashCalls, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and]
        exact Or.inl (Or.inl (Or.inr ⟨j, by simp⟩))
      · simp only [Call.hashCalls, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and]
        exact Or.inl (Or.inl (Or.inr ⟨j, by simp [precommitment]⟩))
  | ragequit => simp [Call.createdEntries] at hec

/-- A spend whose commitment is created and whose opening is named is a created entry. -/
theorem entry_created {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop} {nkOf : F → F} {tr : List Call}
    (hd1 : D1_DepositNote H DAccepts) (ht8 : T8_OutputsWellFormed H TAccepts)
    (hacc : TraceAccepted DAccepts TAccepts RAccepts tr) (hsz : ∀ c ∈ tr, c.SizeOk) (hi : Inj H (traceCalls H nkOf tr))
    {c τ v ah md ℓ : F} (hc : c ∈ createdIn tr)
    (h4 : HCall.c4 ah τ v md ∈ traceCalls H nkOf tr)
    (h2 : HCall.c2 (H.h4 ah τ v md) ℓ ∈ traceCalls H nkOf tr)
    (hce : c = H.h2 (H.h4 ah τ v md) ℓ) : (⟨c, τ, v, ℓ⟩ : NoteEntry) ∈ createdEntries H tr := by
  rw [createdIn_eq (H := H)] at hc
  obtain ⟨⟨cm, τ', v', ℓ'⟩, he, rfl⟩ := List.mem_map.1 hc
  obtain ⟨ah', md', h4', h2', hce'⟩ := created_opens (nkOf := nkOf) hd1 ht8 hacc hsz he
  obtain ⟨_, hτ, hv, _, hℓ⟩ := opening_eq hi h4 h2 h4' h2' (hce.symm.trans hce')
  subst hτ hv hℓ
  exact he

theorem spend_good {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop} {nkOf : F → F} {tr : List Call}
    (hd1 : D1_DepositNote H DAccepts) (hT : TransactSound H TAccepts)
    (hR : RagequitSound H RAccepts) (hex : Executes H nkOf tr)
    (hacc : TraceAccepted DAccepts TAccepts RAccepts tr) (hi : Inj H (traceCalls H nkOf tr))
    {r : F × NoteEntry} (hr : r ∈ spendRecs H tr) : SpendGood H nkOf tr r := by
  obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.1 hr
  have hsub := calls_of_mem (H := H) (nkOf := nkOf) hc
  have ha := accepted_of_mem hacc hc
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hc
  have hchk := hex pre c post rfl
  have hpre : leavesOf H pre <+: leavesOf H (pre ++ c :: post) := by
    simp [leavesOf, List.flatMap_append]
  have hcpre : ∀ b ∈ createdIn pre, b ∈ createdIn (pre ++ c :: post) := by
    intro b hb; simp only [createdIn, List.flatMap_append, List.mem_append]; exact Or.inl hb
  cases c with
  | deposit => simp [Call.spendRecs] at hrc
  | transact n m pub w ts kl =>
      simp only [Call.spendRecs, List.mem_ofFn] at hrc
      obtain ⟨i, rfl⟩ := hrc
      obtain ⟨hsz, _, _, _, _, hroot, hks, _, _⟩ := hchk
      obtain ⟨S, hS, hSR⟩ := hroot
      have hin : ∀ x ∈ ([HCall.c2 w.owner (w.inputs i).secret,
          HCall.c4 (noteAddressHash H w.owner (w.inputs i).secret) (w.inputs i).token
            (w.inputs i).value METADATA_STANDARD,
          HCall.c2 (precommitment H (noteAddressHash H w.owner (w.inputs i).secret)
            (w.inputs i).token (w.inputs i).value METADATA_STANDARD) (w.inputs i).label,
          HCall.c3 COMMITMENT_LEAF_TAG (w.inCommitment H i) (w.inputs i).timestamp,
          HCall.c2 w.nullifyingKey (w.inCommitment H i)] ++
          pairCalls (pathPairs H.h2 (commitmentLeaf H (w.inCommitment H i) (w.inputs i).timestamp)
            (w.inputs i).statePath)),
          x ∈ traceCalls H nkOf (pre ++ Call.transact n m pub w ts kl :: post) := by
        intro x hx
        apply hsub
        simp only [Call.hashCalls, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, List.mem_append.1 hx⟩)))
      have hkc : keystoreCalls H nkOf w.owner w.nullifyingKey w.revocableKey w.keystorePath kl ⊆
          traceCalls H nkOf (pre ++ Call.transact n m pub w ts kl :: post) := by
        intro x hx
        apply hsub
        simp only [Call.hashCalls, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      have hkey := keystore_key hi nkOf w.owner w.nullifyingKey w.revocableKey _
        w.keystorePath kl hkc (hT.t1 n m pub w hsz ha) hks
      have hcr := state_created hi (hS.trans hpre) hSR (w.inputs i).statePath
        (hT.t2 n m pub w hsz ha i) (hin _ (by simp [precommitment, noteAddressHash]))
        (fun p hp => hin _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)))
      refine ⟨entry_created hd1 hT.t8 hacc (fun c hc => sizeOk_of_executes hex hc) hi hcr (hin _ (by simp [precommitment, noteAddressHash])) (hin _ (by simp [precommitment, noteAddressHash]))
          rfl, w.owner, w.nullifyingKey, (w.inputs i).secret, METADATA_STANDARD,
          hT.t4 n m pub w hsz ha i, hkey, hkc (by simp [keystoreCalls]),
          hin _ (by simp [precommitment, noteAddressHash]), hin _ (by simp [precommitment, noteAddressHash]), hin _ (by simp [precommitment, noteAddressHash]), rfl⟩
  | ragequit pub w ts kl =>
      simp only [Call.spendRecs, List.mem_singleton] at hrc
      subst hrc
      obtain ⟨hcr, _, _, _, hks⟩ := hchk
      have hrq : ∀ x ∈ [HCall.c2 pub.owner w.secret,
          HCall.c4 (noteAddressHash H pub.owner w.secret) pub.tokenId pub.value w.metadata,
          HCall.c2 (precommitment H (noteAddressHash H pub.owner w.secret) pub.tokenId pub.value
            w.metadata) pub.label],
          x ∈ traceCalls H nkOf (pre ++ Call.ragequit pub w ts kl :: post) := by
        intro x hx
        apply hsub
        simp only [Call.hashCalls, List.mem_append]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have hkc : keystoreCalls H nkOf pub.owner w.nullifyingKey w.revocableKey w.keystorePath kl ⊆
          traceCalls H nkOf (pre ++ Call.ragequit pub w ts kl :: post) := by
        intro x hx
        apply hsub
        simp only [Call.hashCalls, List.mem_append]
        exact Or.inl hx
      have hkey := keystore_key hi nkOf pub.owner w.nullifyingKey w.revocableKey _
        w.keystorePath kl hkc (hR.r1 pub w ha) hks
      have h2 := hR.r2 pub w ha
      refine ⟨entry_created hd1 hT.t8 hacc (fun c hc => sizeOk_of_executes hex hc) hi (hcpre _ hcr) (hrq _ (by simp [precommitment, noteAddressHash])) (hrq _ (by simp [precommitment, noteAddressHash]))
          h2, pub.owner, w.nullifyingKey, w.secret, w.metadata, hR.r3 pub w ha, hkey,
          hkc (by simp [keystoreCalls]), hrq _ (by simp [precommitment, noteAddressHash]), hrq _ (by simp [precommitment, noteAddressHash]), hrq _ (by simp [precommitment, noteAddressHash]), h2⟩

/-- Without a `Break`, the spends are a sub-multiset of the created entries. -/
theorem spent_subperm {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop} {nkOf : F → F} {tr : List Call}
    (hd1 : D1_DepositNote H DAccepts) (hT : TransactSound H TAccepts)
    (hR : RagequitSound H RAccepts) (hex : Executes H nkOf tr)
    (hacc : TraceAccepted DAccepts TAccepts RAccepts tr) (hi : Inj H (traceCalls H nkOf tr)) :
    ((spendRecs H tr).map Prod.snd).Subperm (createdEntries H tr) := by
  have hg := fun r (hr : r ∈ spendRecs H tr) => spend_good hd1 hT hR hex hacc hi hr
  have hnd : (spendRecs H tr).Nodup := by
    have := spent_nodup tr hex
    rw [spentIn_eq (H := H)] at this
    exact this.of_map _
  refine List.subperm_of_subset (hnd.map_on ?_) ?_
  · intro x hx y hy hxy
    obtain ⟨_, o, nk, s, md, hx1, hxk, hxn, hxo, hx4, hx2, hxc⟩ := hg x hx
    obtain ⟨_, o', nk', s', md', hy1, hyk, hyn, hyo, hy4, hy2, hyc⟩ := hg y hy
    rw [hxy] at hx4 hx2 hxc
    obtain ⟨hah, -, -, -, -⟩ := opening_eq hi hx4 hx2 hy4 hy2 (hxc.symm.trans hyc)
    have ho := hi _ hxo _ hyo hah
    simp only [HCall.c2.injEq] at ho
    have hn := hi _ hxn _ hyn (by show H.h1 nk = H.h1 nk'; rw [hxk, hyk, ho.1])
    simp only [HCall.c1.injEq] at hn
    exact Prod.ext (by rw [hx1, hy1, hn, hxy]) hxy
  · intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
    exact (hg r hr).1

end Spends

/-! ## P1 -/

theorem p1_fromProperties (H : Hashes) : P1_FromProperties H := by
  intro DAccepts TAccepts RAccepts hd1 hT hR nkOf tr hex hacc τ
  by_cases hb : Break H nkOf tr
  · exact Or.inr hb
  left
  have hi := inj_of_not_break hb
  have hid := trace_identity (H := H) hT.t5 τ tr (fun c hc => sizeOk_of_executes hex hc) hacc
  have hsp := subperm_map_sum_le (tokVal τ) (spent_subperm hd1 hT hR hex hacc hi)
  rw [List.map_map] at hsp
  have : ((spendRecs H tr).map (fun r => tokVal τ r.2)) =
      ((spendRecs H tr).map (tokVal τ ∘ Prod.snd)) := rfl
  rw [this] at hid
  omega

end PPStatement
