import Theoretical.Circuits.EncodedOracleDAG

/-! Exact full-wire composition of the reconstructed finite oracle DAG. -/
namespace NuSeal.EncodedOracleDAG
open FiniteRealLaw

theorem law_map_pure {A B : Type} [Fintype A] [Fintype B] (a : A) (f : A → B) :
    (FiniteRealLaw.pure a).map f = FiniteRealLaw.pure (f a) := by
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, expect_pure]

theorem law_map_map {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (μ : FiniteRealLaw A) (f : A → B) (g : B → C) :
    (μ.map f).map g = μ.map (fun a => g (f a)) := by
  apply eq_of_expect_eq
  intro test
  simp only [expect_map]

theorem law_map_bind {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (μ : FiniteRealLaw A) (K : A → FiniteRealLaw B) (f : B → C) :
    (μ.bind K).map f = μ.bind (fun a => (K a).map f) := by
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, expect_bind]

namespace Program
variable {σ : Signature}

/-- Append q's sites exactly once, retaining all p's existing wires. -/
def compose {n w v : Nat} (p : Program σ n w) (q : Program σ w v) : Program σ n v :=
  match q with
  | .inputs _ => p
  | .const prev bit => .const (p.compose prev) bit
  | .nand prev left right => .nand (p.compose prev) left right
  | .oracle prev op args enable => .oracle (p.compose prev) op args enable

theorem eval_compose (sem : Semantics σ) {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) (x : Bits n) :
    (p.compose q).eval sem x = (p.eval sem x).bind (fun a => q.eval sem a) := by
  induction q with
  | inputs => exact (FiniteRealLaw.bind_pure _).symm
  | const prev bit ih =>
      apply eq_of_expect_eq
      intro test
      simp only [compose, eval, ih, expect_map, expect_bind]
  | nand prev left right ih =>
      apply eq_of_expect_eq
      intro test
      simp only [compose, eval, ih, expect_map, expect_bind]
  | oracle prev op args enable ih =>
      apply eq_of_expect_eq
      intro test
      simp only [compose, eval, ih, expect_bind]

@[simp] theorem constants_compose {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) :
    (p.compose q).constants = p.constants + q.constants := by
  induction q <;> simp_all [compose, constants, Nat.add_assoc]

@[simp] theorem gates_compose {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) :
    (p.compose q).gates = p.gates + q.gates := by
  induction q <;> simp_all [compose, gates, Nat.add_assoc]

@[simp] theorem calls_compose {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) :
    (p.compose q).calls = p.calls + q.calls := by
  induction q <;> simp_all [compose, calls, Nat.add_assoc]

@[simp] theorem oracleWires_compose {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) :
    (p.compose q).oracleWires = p.oracleWires + q.oracleWires := by
  induction q <;> simp_all [compose, oracleWires, Nat.add_assoc]

@[simp] theorem oracleCost_compose (price : σ.Op → Nat) {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) :
    (p.compose q).oracleCost price = p.oracleCost price + q.oracleCost price := by
  induction q <;> simp_all [compose, oracleCost, Nat.add_assoc]

@[simp] theorem inputWire_compose {n w v : Nat}
    (p : Program σ n w) (q : Program σ w v) (i : Fin n) :
    (p.compose q).inputWire i = q.inputWire (p.inputWire i) := by
  induction q <;> simp_all [compose, inputWire]

end Program
end NuSeal.EncodedOracleDAG
