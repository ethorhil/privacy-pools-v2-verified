import PPStatement.PerLabel

/-!
# The statement, as one proposition

`HoldsForSignals` (below) is what the proof side must show of the three circuits. It is `Holds`
with the order of the public values fixed. `Holds H DAccepts TAccepts RAccepts` is the statement
over public values by meaning:
`DAccepts pub w` reads "the deposit circuit's constraints are satisfied by an assignment whose
public signals are `pub` and whose private inputs mean `w`", and likewise `TAccepts n m` for the
transact circuit with `n` notes spent and `m` created, and `RAccepts` for ragequit. How the
circuits' signals are read into `pub` and `w` is the proof side's to state.

Each field is one numbered property of `properties.md` and `STATEMENT.md`. The transact fields are
claimed for the deployed sizes only (`DeployedSize`). Nothing here is a hypothesis about the hash
functions: `H` is arbitrary.

`Holds.sequences` joins the statement to the claims over sequences of operations: for any
circuits for which `Holds`, the pool model of `Conservation.lean` never pays out more than was
paid in per token (P1), never charges a label more than was deposited under it (P2), and a
transact charges only approved labels (P3), each unless a named hash event happened.
-/

namespace PPStatement

/-- The frozen statement about the three circuits. -/
structure Holds (H : Hashes) (DAccepts : DepositPublic → DepositWitness → Prop)
    (TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop)
    (RAccepts : RagequitPublic → RagequitWitness → Prop) : Prop where
  /-- D1: the deposit commitment is a note of the public token and value with a derived label. -/
  d1 : D1_DepositNote H DAccepts
  /-- D2: honest deposits can be proved. -/
  d2 : D2_DepositComplete H DAccepts
  /-- T1 to T8, for the deployed sizes. -/
  transact : TransactSound H TAccepts
  /-- T10: honest transacts can be proved. -/
  t10 : T10_TransactComplete H TAccepts
  /-- R1 to R3. -/
  ragequit : RagequitSound H RAccepts
  /-- R4: honest ragequits can be proved. -/
  r4 : R4_RagequitComplete H RAccepts

/-- **The statement, with the order of the public values fixed.** The circuits are given over
their public signal vectors, in the order the verifiers receive them: `DSig s w` reads "the
deposit circuit's constraints are satisfied by an assignment whose public signals, in verifier
order, are `s`, and whose private inputs mean `w`"; likewise `TSig n m` (a vector of `n + m + 6`
signals) and `RSig` (7 signals). The signals are read into their meanings by
`DepositPublic.ofSignals`, `TransactPublic.ofSignals` and `RagequitPublic.ofSignals`, which follow
the contracts (`PL:77-106`, `TVR:94-104`, `PL:181-230`). Each of the three readings is one-to-one.

This is the proposition the proof side must show. Only the reading of the private inputs into
the witness structures is left to it. (Added after an outside review: with `Holds` alone, a proof
side that read two public signals in the wrong order could still prove every field.) -/
def HoldsForSignals (H : Hashes) (DSig : (Fin 4 → F) → DepositWitness → Prop)
    (TSig : (n m : ℕ) → (Fin (n + m + 6) → F) → TransactWitness n m → Prop)
    (RSig : (Fin 7 → F) → RagequitWitness → Prop) : Prop :=
  Holds H
    (fun pub w => ∃ s, DepositPublic.ofSignals s = pub ∧ DSig s w)
    (fun n m pub w => ∃ s, TransactPublic.ofSignals n m s = pub ∧ TSig n m s w)
    (fun pub w => ∃ s, RagequitPublic.ofSignals s = pub ∧ RSig s w)

/-- The statement implies the three claims over sequences of operations. -/
theorem Holds.sequences {H : Hashes} {DAccepts : DepositPublic → DepositWitness → Prop}
    {TAccepts : (n m : ℕ) → TransactPublic n m → TransactWitness n m → Prop}
    {RAccepts : RagequitPublic → RagequitWitness → Prop}
    (h : Holds H DAccepts TAccepts RAccepts) :
    P1_NoNetOutflow H DAccepts TAccepts RAccepts ∧
    P2_PerLabel H DAccepts TAccepts RAccepts ∧
    P3_ApprovedCharges H TAccepts :=
  ⟨p1_fromProperties H DAccepts TAccepts RAccepts h.d1 h.transact h.ragequit,
   p2_fromProperties H DAccepts TAccepts RAccepts h.d1 h.transact h.ragequit,
   p3_fromProperties H h.transact.t3⟩

end PPStatement
