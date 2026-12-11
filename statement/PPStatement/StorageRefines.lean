import PPStatement.Storage
import PPStatement.TreeAgree
import PPStatement.ConservationProof

/-!
# Every run of the storage machine is an executed trace

`run_refines`: every `Run` of `Storage.lean` in which every accepted proof's witness is accepted by
its circuit has an image in the trace model of `Conservation.lean`: a list of `Call`s, one per
deposit, transact and ragequit, with the same public values, witnesses and block times, that
`Executes` (for every registry of nullifying-key hashes that extends the keystore's) and is
`TraceAccepted`. The keystore calls and ASP postings have no image.

`image_paid`: the image pays in and out exactly what the run pays, per token.

`storage_P1`: so P1 holds for the storage machine: from D1, T1-T8 and R1-R3, every run pays out at
most what was paid in per token, or a named hash event (`Break`) happened in its image.

What the proof uses of the storage machine beyond `CallChecks`, as invariants (`StorageInv`):
* the state tree's leaves are the image's leaves, and every root in the buffer is the
  `leanRoot` of a prefix of them, hence (`treeAgree`, non-zero) its `imtRoot` (K4);
* `commitments` and `spentNullifiers` are non-zero exactly on the image's created commitments and
  spent identifiers, because every call writes a non-zero block time (`now ≠ 0`);
* every keystore leaf list the keystore had is built from (account, digest) pairs of accounts
  registered at the time, and a registered account's nullifying-key hash never changes
  (registration requires `nullifyingKeys[account] = 0`, `Keystore.sol:202-206`; update keeps it,
  `:108-112`), so one registry `nkOf` serves the whole run (K7);
* every root the keystore accepts is the current root or one with a non-zero valid-until time,
  and each is the `leanRoot` of a leaf list it had.
The deployed sizes are not a storage fact: `hsz` says the registered verifiers have deployed sizes
(K11).
-/

namespace PPStatement

/-! ## The image of a run -/

/-- The call of `Conservation.lean` that a proof call of the storage machine becomes. `kl` is
free here; `run_refines` picks the keystore's (account, digest) pairs of the root shown. -/
inductive StepCall : PoolStep → Call → Prop
  | deposit {p now co ver w} : StepCall (.deposit p now co ver w) (.deposit p w (tsF now))
  | transact {n m p now ca co ver w kl} :
      StepCall (.transact n m p now ca co ver w) (.transact n m p w (tsF now) kl)
  | ragequit {p snd now ver w kl} :
      StepCall (.ragequit p snd now ver w) (.ragequit p w (tsF now) kl)

/-- The calls with no image: keystore and ASP registry. -/
def PoolStep.IsAdmin : PoolStep → Prop
  | .register .. => True
  | .updateAuth .. => True
  | .postASP _ => True
  | _ => False

/-- `Image tr trB`: `trB` is `tr` with every proof call replaced by its `Call` and every other
call dropped, in order. -/
inductive Image : List PoolStep → List Call → Prop
  | nil : Image [] []
  | call {tr trB st c} : Image tr trB → StepCall st c → Image (tr ++ [st]) (trB ++ [c])
  | admin {tr trB st} : Image tr trB → st.IsAdmin → Image (tr ++ [st]) trB

theorem stepCall_paid {st : PoolStep} {c : Call} (h : StepCall st c) (τ : F) :
    c.paidIn τ = st.paidIn τ ∧ c.paidOut τ = st.paidOut τ := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem isAdmin_paid {st : PoolStep} (h : st.IsAdmin) (τ : F) :
    st.paidIn τ = 0 ∧ st.paidOut τ = 0 := by
  cases st <;> simp_all [PoolStep.IsAdmin, PoolStep.paidIn, PoolStep.paidOut]

/-- The image pays in and out what the run pays, per token. -/
theorem image_paid {tr : List PoolStep} {trB : List Call} (h : Image tr trB) (τ : F) :
    paidIn trB τ = runPaidIn tr τ ∧ paidOut trB τ = runPaidOut tr τ := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | call _ hc ih =>
      obtain ⟨h1, h2⟩ := stepCall_paid hc τ
      simp only [paidIn, paidOut, runPaidIn, runPaidOut, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
      omega
  | admin _ ha ih =>
      obtain ⟨h1, h2⟩ := isAdmin_paid ha τ
      simp only [paidIn, paidOut, runPaidIn, runPaidOut, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
      omega

/-! ## The invariant -/

section Inv

variable (H : Hashes)

/-- `nk'` agrees with `nk` wherever `nk` is non-zero: a later registry of the same keystore. -/
def Extends (nk nk' : F → F) : Prop := ∀ a, nk a ≠ 0 → nk' a = nk a

/-- The leaf list `K` is built from (account, digest) pairs of accounts registered in `nk`. -/
def KsGood (nk : F → F) (K : List F) : Prop :=
  ∃ kl : List (F × F), K = kl.map (ksLeaf H nk) ∧ ∀ ad ∈ kl, nk ad.1 ≠ 0

/-- What a storage state knows about the image `trB` of the run that reached it. -/
structure StorageInv (s : PoolState) (trB : List Call) : Prop where
  tree : s.tree = leavesOf H trB
  roots : ∀ r ∈ s.rootHist, ∃ S, S <+: s.tree ∧ leanRoot H.h2 S = r
  created : ∀ c, s.commitments c ≠ 0 ↔ c ∈ createdIn trB
  spent : ∀ x, s.spent x ≠ 0 ↔ x ∈ spentIn trB
  cur : s.ksCurrent = leanRoot H.h2 s.ks
  ksIn : s.ks = [] ∨ s.ks ∈ s.ksHist
  hist : ∀ K ∈ s.ksHist, KsGood H s.nkh K
  valid : ∀ r, s.ksValidUntil r ≠ 0 → ∃ K ∈ s.ksHist, leanRoot H.h2 K = r
  exec : ∀ nkOf : F → F, Extends s.nkh nkOf → Executes H nkOf trB

end Inv

/-! ## Lemmas -/

section Lemmas

variable {H : Hashes} {cfg : Config}

theorem ite_some {α : Type} {c : Prop} {_ : Decidable c} {x : Option α} {y : α}
    (h : (if c then x else none) = some y) : c ∧ x = some y := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, h⟩
  · rw [if_neg hc] at h; exact absurd h (by simp)

theorem ite_none_some {α : Type} {c : Prop} {_ : Decidable c} {x : Option α} {y : α}
    (h : (if c then none else x) = some y) : ¬ c ∧ x = some y := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact absurd h (by simp)
  · rw [if_neg hc] at h; exact ⟨hc, h⟩

theorem leanRoot_nil (h2 : F → F → F) : leanRoot h2 [] = 0 := rfl

theorem imtRoot_of_leanRoot {h2 : F → F → F} {L : List F} {r : F} (h : leanRoot h2 L = r)
    (hr : r ≠ 0) : imtRoot h2 L = some r := by
  rcases eq_or_ne L [] with rfl | hne
  · exact absurd (h.symm.trans (leanRoot_nil h2)) hr
  · rw [(treeAgree h2 L hne).1, h]

theorem mem_ofFn_self {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) : f i ∈ List.ofFn f := by
  simp [List.mem_ofFn]

theorem createdIn_snoc (tr : List Call) (c : Call) :
    createdIn (tr ++ [c]) = createdIn tr ++ c.created := by
  simp [createdIn]

theorem spentIn_snoc (tr : List Call) (c : Call) :
    spentIn (tr ++ [c]) = spentIn tr ++ c.spent := by
  simp [spentIn]

theorem leavesOf_snoc (tr : List Call) (c : Call) :
    leavesOf H (tr ++ [c]) = leavesOf H tr ++ c.leaves H := by
  simp [leavesOf]

theorem executes_snoc {nkOf : F → F} {tr : List Call} {c : Call} (h : Executes H nkOf tr)
    (hc : CallChecks H nkOf tr c) : Executes H nkOf (tr ++ [c]) := by
  intro pre x post heq
  rcases List.eq_nil_or_concat post with rfl | ⟨post', y, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' heq rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h1; subst h2; exact hc
  · have heq' : tr ++ [c] = (pre ++ x :: post') ++ [y] := by simpa using heq
    obtain ⟨h1, -⟩ := List.append_inj' heq' rfl
    exact h pre x post' h1

theorem traceAccepted_snoc {DA : DepositPublic → DepositWitness → Prop}
    {TA : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RA : RagequitPublic → RagequitWitness → Prop} {tr : List Call} {c : Call}
    (h : TraceAccepted DA TA RA tr) (hc : TraceAccepted DA TA RA [c]) :
    TraceAccepted DA TA RA (tr ++ [c]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · exact hc x hx

theorem insertLeaves_eq {s s' : PoolState} {ls : List F}
    (h : s.insertLeaves H cfg ls = some s') :
    s' = { s with tree := s.tree ++ ls, rootHist := leanRoot H.h2 (s.tree ++ ls) :: s.rootHist } := by
  unfold PoolState.insertLeaves at h
  obtain ⟨-, h⟩ := ite_some h
  exact (Option.some.inj h).symm

theorem roots_insert {tree hist : List F}
    (h : ∀ r ∈ hist, ∃ S, S <+: tree ∧ leanRoot H.h2 S = r) (ls : List F) :
    ∀ r ∈ leanRoot H.h2 (tree ++ ls) :: hist, ∃ S, S <+: tree ++ ls ∧ leanRoot H.h2 S = r := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨_, List.prefix_refl _, rfl⟩
  · obtain ⟨S, hS, rfl⟩ := h r hr
    exact ⟨S, hS.trans (List.prefix_append _ _), rfl⟩

theorem map_ksLeaf_congr {nk nk' : F → F} {kl : List (F × F)} (hreg : ∀ ad ∈ kl, nk ad.1 ≠ 0)
    (hext : Extends nk nk') : kl.map (ksLeaf H nk') = kl.map (ksLeaf H nk) :=
  List.map_congr_left (fun ad had => by simp only [ksLeaf, hext ad.1 (hreg ad had)])

theorem ksGood_mono {nk nk' : F → F} {K : List F} (hext : Extends nk nk') (h : KsGood H nk K) :
    KsGood H nk' K := by
  obtain ⟨kl, hK, hreg⟩ := h
  exact ⟨kl, by rw [hK]; exact (map_ksLeaf_congr hreg hext).symm,
    fun ad had => by rw [hext _ (hreg ad had)]; exact hreg ad had⟩

theorem extends_trans {a b c : F → F} (h1 : Extends a b) (h2 : Extends b c) : Extends a c := by
  intro x hx
  have hb := h1 x hx
  rw [h2 x (by rw [hb]; exact hx), hb]

theorem ksGood_current {s : PoolState} {trB : List Call} (hI : StorageInv H s trB) :
    KsGood H s.nkh s.ks := by
  rcases hI.ksIn with hnil | hmem
  · exact ⟨[], by rw [hnil]; rfl, by simp⟩
  · exact hI.hist _ hmem

/-- A state root the pool accepts is the tree root of a prefix of the image's leaves (K4). -/
theorem stateRoot_check {s : PoolState} {trB : List Call} (hI : StorageInv H s trB) {r : F}
    (hr : s.knownStateRoot cfg r) : ∃ S, S <+: leavesOf H trB ∧ imtRoot H.h2 S = some r := by
  obtain ⟨hr0, hmem⟩ := hr
  obtain ⟨S, hS, hSr⟩ := hI.roots r (List.mem_of_mem_take hmem)
  exact ⟨S, by rw [← hI.tree]; exact hS, imtRoot_of_leanRoot hSr hr0⟩

/-- A keystore root the keystore accepts is the tree root of a leaf list built from registered
accounts' pairs (K7). -/
theorem keystoreRoot_check {s : PoolState} {trB : List Call} (hI : StorageInv H s trB) {now : ℕ}
    {r : F} (hr : s.knownKeystoreRoot now r) :
    ∃ kl : List (F × F), imtRoot H.h2 (kl.map (ksLeaf H s.nkh)) = some r ∧
      ∀ ad ∈ kl, s.nkh ad.1 ≠ 0 := by
  obtain ⟨hr0, hcur | hlive⟩ := hr
  · rcases hI.ksIn with hnil | hmem
    · exact absurd (by rw [hcur, hI.cur, hnil]; rfl) hr0
    · obtain ⟨kl, hkl, hreg⟩ := hI.hist _ hmem
      exact ⟨kl, by rw [← hkl]; exact imtRoot_of_leanRoot (by rw [hcur, hI.cur]) hr0, hreg⟩
  · obtain ⟨K, hK, hKr⟩ := hI.valid r (by omega)
    obtain ⟨kl, hkl, hreg⟩ := hI.hist K hK
    exact ⟨kl, by rw [← hkl]; exact imtRoot_of_leanRoot hKr hr0, hreg⟩

/-- `_updateRoot` keeps the keystore part of the invariant. -/
theorem valid_setKeystore {s : PoolState} (now : ℕ) (ks' : List F)
    (hcur : s.ksCurrent = leanRoot H.h2 s.ks) (hin : s.ks = [] ∨ s.ks ∈ s.ksHist)
    (hvalid : ∀ r, s.ksValidUntil r ≠ 0 → ∃ K ∈ s.ksHist, leanRoot H.h2 K = r) :
    ∀ r, (s.setKeystore H cfg now ks').ksValidUntil r ≠ 0 →
      ∃ K ∈ (s.setKeystore H cfg now ks').ksHist, leanRoot H.h2 K = r := by
  intro r hr
  change Function.update (if s.ksCurrent ≠ 0 then
      Function.update s.ksValidUntil s.ksCurrent (now + cfg.keystoreRootLiveness)
    else s.ksValidUntil) (leanRoot H.h2 ks') 0 r ≠ 0 at hr
  show ∃ K ∈ ks' :: s.ksHist, leanRoot H.h2 K = r
  have hmono : ∀ K ∈ s.ksHist, K ∈ ks' :: s.ksHist := fun K hK => List.mem_cons_of_mem _ hK
  by_cases h1 : r = leanRoot H.h2 ks'
  · exact ⟨ks', List.mem_cons_self .., h1.symm⟩
  rw [Function.update_apply, if_neg h1] at hr
  by_cases h2 : s.ksCurrent ≠ 0
  · rw [if_pos h2, Function.update_apply] at hr
    by_cases h3 : r = s.ksCurrent
    · rcases hin with hnil | hmem
      · exact absurd (by rw [hcur, hnil]; rfl) h2
      · exact ⟨s.ks, hmono _ hmem, by rw [h3, hcur]⟩
    · rw [if_neg h3] at hr
      obtain ⟨K, hK, hKr⟩ := hvalid r hr
      exact ⟨K, hmono K hK, hKr⟩
  · rw [if_neg h2] at hr
    obtain ⟨K, hK, hKr⟩ := hvalid r hr
    exact ⟨K, hmono K hK, hKr⟩

end Lemmas

/-! ## One call -/

section Steps

variable {H : Hashes} {cfg : Config}

theorem inv_initial : StorageInv H PoolState.initial [] where
  tree := rfl
  roots := by simp [PoolState.initial]
  created := by simp [PoolState.initial, createdIn]
  spent := by simp [PoolState.initial, spentIn]
  cur := rfl
  ksIn := Or.inl rfl
  hist := by simp [PoolState.initial]
  valid := by simp [PoolState.initial]
  exec := by
    intro nkOf _ pre c post h
    simp at h

theorem step_deposit {s s' : PoolState} {trB : List Call} {p : DepositPublic} {now : ℕ}
    {co ver : Prop} (w : DepositWitness) (hI : StorageInv H s trB)
    (h : s.deposit H cfg p now co ver = some s') :
    ver ∧ StorageInv H s' (trB ++ [.deposit p w (tsF now)]) := by
  unfold PoolState.deposit at h
  obtain ⟨⟨hver, -, htok, hnew, hnow⟩, h⟩ := ite_some h
  have hs' := insertLeaves_eq h
  subst hs'
  refine ⟨hver, ?_⟩
  exact
  { tree := by rw [leavesOf_snoc, ← hI.tree]; rfl
    roots := roots_insert hI.roots _
    created := by
      intro c
      show Function.update s.commitments p.commitment now c ≠ 0 ↔ _
      rw [createdIn_snoc, List.mem_append, Function.update_apply]
      simp only [Call.created, List.mem_singleton]
      by_cases hc : c = p.commitment
      · simp only [hc, or_true, iff_true]; exact hnow
      · simp only [hc, or_false]; exact hI.created c
    spent := by
      intro x
      rw [spentIn_snoc]
      simp only [Call.spent, List.append_nil]
      exact hI.spent x
    cur := hI.cur
    ksIn := hI.ksIn
    hist := hI.hist
    valid := hI.valid
    exec := fun nkOf hext => executes_snoc (hI.exec nkOf hext)
      ⟨fun hm => (hI.created _).2 hm hnew, htok⟩ }

theorem step_transact (hsz : ∀ n m, cfg.sizes n m → DeployedSize n m) {s s' : PoolState}
    {trB : List Call} {n m : ℕ} {p : TransactPublic n m} {now : ℕ} {ca co ver : Prop}
    (w : TransactWitness n m) (hI : StorageInv H s trB)
    (h : s.transact H cfg p now ca co ver = some s') :
    ver ∧ ∃ kl, StorageInv H s' (trB ++ [.transact n m p w (tsF now) kl]) := by
  unfold PoolState.transact at h
  dsimp only at h
  obtain ⟨⟨-, -, hroot, hks, -, htok, -, -, hsize, hver, hcs, hcsnd, hns, hnsnd, hnow, hamt⟩, h⟩ :=
    ite_some h
  obtain ⟨kl, hklr, hreg⟩ := keystoreRoot_check hI hks
  obtain ⟨S, hS, hSr⟩ := stateRoot_check (cfg := cfg) hI hroot
  have hs' := insertLeaves_eq h
  subst hs'
  refine ⟨hver, kl, ?_⟩
  exact
  { tree := by rw [leavesOf_snoc, ← hI.tree]; rfl
    roots := roots_insert hI.roots _
    created := by
      intro c
      show (if c ∈ List.ofFn p.outputCommitments then now else s.commitments c) ≠ 0 ↔ _
      rw [createdIn_snoc, List.mem_append]
      simp only [Call.created]
      by_cases hc : c ∈ List.ofFn p.outputCommitments
      · simp only [hc, or_true, iff_true]; exact hnow
      · simp only [hc, or_false]; exact hI.created c
    spent := by
      intro x
      show (if x ∈ List.ofFn p.nullifierHashes then now else s.spent x) ≠ 0 ↔ _
      rw [spentIn_snoc, List.mem_append]
      simp only [Call.spent]
      by_cases hx : x ∈ List.ofFn p.nullifierHashes
      · simp only [hx, or_true, iff_true]; exact hnow
      · simp only [hx, or_false]; exact hI.spent x
    cur := hI.cur
    ksIn := hI.ksIn
    hist := hI.hist
    valid := hI.valid
    exec := fun nkOf hext => executes_snoc (hI.exec nkOf hext)
      ⟨hsz n m hsize, hcsnd,
        fun j hj => (hI.created _).2 hj (hcs _ (mem_ofFn_self _ j)), hnsnd,
        fun i hi => (hI.spent _).2 hi (hns _ (mem_ofFn_self _ i)), ⟨S, hS, hSr⟩,
        by rw [map_ksLeaf_congr hreg hext]; exact hklr, hamt, fun _ => htok⟩ }

theorem step_ragequit {s s' : PoolState} {trB : List Call} {p : RagequitPublic} {snd now : ℕ}
    {ver : Prop} (w : RagequitWitness) (hI : StorageInv H s trB)
    (h : s.ragequit H cfg p snd now ver = some s') :
    ver ∧ ∃ kl, StorageInv H s' (trB ++ [.ragequit p w (tsF now) kl]) := by
  unfold PoolState.ragequit at h
  obtain ⟨⟨-, hval, hcm, hun, hks, hver, htok, hnow⟩, h⟩ := ite_some h
  obtain ⟨kl, hklr, hreg⟩ := keystoreRoot_check hI hks
  have hs' := insertLeaves_eq h
  subst hs'
  refine ⟨hver, kl, ?_⟩
  exact
  { tree := by rw [leavesOf_snoc, ← hI.tree]; rfl
    roots := roots_insert hI.roots _
    created := by
      intro c
      rw [createdIn_snoc]
      simp only [Call.created, List.append_nil]
      exact hI.created c
    spent := by
      intro x
      show Function.update s.spent p.nullifierHash now x ≠ 0 ↔ _
      rw [spentIn_snoc, List.mem_append, Function.update_apply]
      simp only [Call.spent, List.mem_singleton]
      by_cases hx : x = p.nullifierHash
      · simp only [hx, or_true, iff_true]; exact hnow
      · simp only [hx, or_false]; exact hI.spent x
    cur := hI.cur
    ksIn := hI.ksIn
    hist := hI.hist
    valid := hI.valid
    exec := fun nkOf hext => executes_snoc (hI.exec nkOf hext)
      ⟨(hI.created _).1 hcm, fun hm => (hI.spent _).2 hm hun, hval, htok,
        by rw [map_ksLeaf_congr hreg hext]; exact hklr⟩ }

theorem step_register {s s' : PoolState} {trB : List Call} {a d k : F} {now : ℕ}
    (hI : StorageInv H s trB) (h : s.register H cfg a d k now = some s') : StorageInv H s' trB := by
  unfold PoolState.register at h
  dsimp only at h
  obtain ⟨⟨ha, hk, -, -, -⟩, h⟩ := ite_some h
  cases Option.some.inj h
  have hext : Extends s.nkh (Function.update s.nkh a k) := by
    intro x hx
    have hxa : x ≠ a := fun e => hx (e ▸ ha)
    rw [Function.update_apply, if_neg hxa]
  obtain ⟨kl, hkl, hreg⟩ := ksGood_current hI
  exact
  { tree := hI.tree
    roots := hI.roots
    created := hI.created
    spent := hI.spent
    cur := rfl
    ksIn := Or.inr (List.mem_cons_self ..)
    hist := by
      intro K hK
      rcases List.mem_cons.1 hK with rfl | hK
      · refine ⟨kl ++ [(a, d)], ?_, ?_⟩
        · show s.ks ++ [keystoreLeaf H a k d] =
            (kl ++ [(a, d)]).map (ksLeaf H (Function.update s.nkh a k))
          rw [List.map_append, map_ksLeaf_congr hreg hext, ← hkl]
          simp [ksLeaf, Function.update_apply]
        · intro ad had
          rcases List.mem_append.1 had with had | had
          · show Function.update s.nkh a k ad.1 ≠ 0
            rw [hext _ (hreg ad had)]; exact hreg ad had
          · rw [List.mem_singleton.1 had]
            show Function.update s.nkh a k a ≠ 0
            simpa [Function.update_apply] using hk
      · exact ksGood_mono hext (hI.hist K hK)
    valid := valid_setKeystore (s := { s with nkh := Function.update s.nkh a k }) now _
      hI.cur hI.ksIn hI.valid
    exec := fun nkOf hext' => hI.exec nkOf (extends_trans hext hext') }

theorem step_updateAuth {s s' : PoolState} {trB : List Call} {a od nd : F} {now : ℕ}
    (hI : StorageInv H s trB) (h : s.updateAuth H cfg a od nd now = some s') : StorageInv H s' trB := by
  unfold PoolState.updateAuth at h
  by_cases ha : s.nkh a = 0
  · rw [if_pos ha] at h; exact absurd h (by simp)
  rw [if_neg ha] at h
  cases hu : updateLeaves s.ks (keystoreLeaf H a (s.nkh a) od) (keystoreLeaf H a (s.nkh a) nd) with
  | none => rw [hu] at h; exact absurd h (by simp)
  | some ks' =>
    rw [hu] at h
    have h' : some (s.setKeystore H cfg now ks') = some s' := h
    cases Option.some.inj h'
    unfold updateLeaves at hu
    obtain ⟨-, hu⟩ := ite_none_some hu
    cases Option.some.inj hu
    obtain ⟨kl, hkl, hreg⟩ := ksGood_current hI
    exact
    { tree := hI.tree
      roots := hI.roots
      created := hI.created
      spent := hI.spent
      cur := rfl
      ksIn := Or.inr (List.mem_cons_self ..)
      hist := by
        intro K hK
        rcases List.mem_cons.1 hK with rfl | hK
        · refine ⟨kl.map (fun ad =>
              if ksLeaf H s.nkh ad = keystoreLeaf H a (s.nkh a) od then (a, nd) else ad), ?_, ?_⟩
          · rw [hkl, List.map_map, List.map_map]
            apply List.map_congr_left
            intro ad _
            simp only [Function.comp]
            split_ifs <;> rfl
          · intro ad' had'
            obtain ⟨ad, had, rfl⟩ := List.mem_map.1 had'
            split_ifs
            · exact ha
            · exact hreg ad had
        · exact hI.hist K hK
      valid := valid_setKeystore now _ hI.cur hI.ksIn hI.valid
      exec := hI.exec }

theorem step_postASP {s s' : PoolState} {trB : List Call} {r : F}
    (hI : StorageInv H s trB) (h : s.postASP r = some s') : StorageInv H s' trB := by
  unfold PoolState.postASP at h
  obtain ⟨-, h⟩ := ite_some h
  cases Option.some.inj h
  exact
  { tree := hI.tree
    roots := hI.roots
    created := hI.created
    spent := hI.spent
    cur := hI.cur
    ksIn := hI.ksIn
    hist := hI.hist
    valid := hI.valid
    exec := hI.exec }

end Steps

/-! ## Runs -/

variable (H : Hashes) (cfg : Config)

/-- **Every run is an executed trace.** A run of the storage machine in which every accepted
proof's witness is accepted by its circuit has an image that `Executes` for every registry that
extends the final keystore's, and is `TraceAccepted`. `hsz`: the registered transact verifiers
have deployed sizes (K11). -/
theorem run_refines (hsz : ∀ n m, cfg.sizes n m → DeployedSize n m)
    {DA : DepositPublic → DepositWitness → Prop}
    {TA : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RA : RagequitPublic → RagequitWitness → Prop}
    {tr : List PoolStep} {s : PoolState} (hrun : Run H cfg tr s)
    (hacc : ∀ st ∈ tr, st.Accepted DA TA RA) :
    ∃ trB, Image tr trB ∧ StorageInv H s trB ∧ TraceAccepted DA TA RA trB := by
  induction hrun with
  | nil => exact ⟨[], .nil, inv_initial, fun c hc => by simp at hc⟩
  | @snoc tr s s' st _ hstep ih =>
    obtain ⟨trB, himg, hI, hTA⟩ := ih (fun x hx => hacc x (List.mem_append_left _ hx))
    have hst := hacc st (List.mem_append_right _ (List.mem_singleton_self _))
    cases st with
    | deposit p now co ver w =>
      obtain ⟨hver, hI'⟩ := step_deposit w hI hstep
      exact ⟨_, .call himg .deposit, hI', traceAccepted_snoc hTA (fun x hx => by
        obtain rfl := List.mem_singleton.1 hx; exact hst hver)⟩
    | transact n m p now ca co ver w =>
      obtain ⟨hver, kl, hI'⟩ := step_transact hsz w hI hstep
      exact ⟨_, .call himg .transact, hI', traceAccepted_snoc hTA (fun x hx => by
        obtain rfl := List.mem_singleton.1 hx; exact hst hver)⟩
    | ragequit p snd now ver w =>
      obtain ⟨hver, kl, hI'⟩ := step_ragequit w hI hstep
      exact ⟨_, .call himg .ragequit, hI', traceAccepted_snoc hTA (fun x hx => by
        obtain rfl := List.mem_singleton.1 hx; exact hst hver)⟩
    | register a d k now =>
      exact ⟨trB, .admin himg trivial, step_register hI hstep, hTA⟩
    | updateAuth a o n now =>
      exact ⟨trB, .admin himg trivial, step_updateAuth hI hstep, hTA⟩
    | postASP r =>
      exact ⟨trB, .admin himg trivial, step_postASP hI hstep, hTA⟩

/-- **P1 for the storage machine.** From D1, T1-T8 and R1-R3: every run in which every accepted
proof's witness is accepted pays out at most what was paid in, per token, or a named hash event
(`Break`) happened in its image. The image is the run's proof calls, in order, with their public
values, witnesses and block times; it executes and pays exactly what the run pays. -/
theorem storage_P1 (hsz : ∀ n m, cfg.sizes n m → DeployedSize n m)
    {DA : DepositPublic → DepositWitness → Prop}
    {TA : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RA : RagequitPublic → RagequitWitness → Prop}
    (hD : D1_DepositNote H DA) (hT : TransactSound H TA) (hR : RagequitSound H RA)
    {tr : List PoolStep} {s : PoolState} (hrun : Run H cfg tr s)
    (hacc : ∀ st ∈ tr, st.Accepted DA TA RA) :
    ∃ trB, Image tr trB ∧ Executes H s.nkh trB ∧ TraceAccepted DA TA RA trB ∧
      ∀ τ, paidIn trB τ = runPaidIn tr τ ∧ paidOut trB τ = runPaidOut tr τ ∧
        (runPaidOut tr τ ≤ runPaidIn tr τ ∨ Break H s.nkh trB) := by
  obtain ⟨trB, himg, hI, hTA⟩ := run_refines H cfg hsz hrun hacc
  have hex := hI.exec s.nkh (fun _ _ => rfl)
  refine ⟨trB, himg, hex, hTA, fun τ => ?_⟩
  obtain ⟨hin, hout⟩ := image_paid himg τ
  refine ⟨hin, hout, ?_⟩
  rw [← hin, ← hout]
  exact p1_fromProperties H DA TA RA hD hT hR s.nkh trB hex hTA τ

end PPStatement
