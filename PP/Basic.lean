-- A trivial theorem with no axioms: a smoke test for the axiom check (`PP/Axioms.lean`).
namespace PP

theorem gate_smoke : (1 : Nat) + 1 = 2 := rfl

end PP
