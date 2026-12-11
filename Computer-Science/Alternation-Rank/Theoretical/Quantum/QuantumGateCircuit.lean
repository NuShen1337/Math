import Theoretical.Quantum.QuantumGateCircuitModel
import Theoretical.Quantum.CoherentBatch

open scoped BigOperators

namespace NPOracle.QuantumQuery.GateCircuit

variable {G : Type} {library : Library G} {n : Nat}

def Call.coordinates (call : Call library n) :
    Bits n ≃ Bits (library.arity call.gate) × Bits (n - library.arity call.gate) :=
  wireLayout call.fits call.order

theorem Call.eval_coordinate (call : Call library n) (x : State n)
    (target : Bits (library.arity call.gate)) (spectator : Bits (n - library.arity call.gate)) :
    call.eval x (call.coordinates.symm (target, spectator)) =
      library.action call.gate (slice (basisRelabel call.coordinates x) spectator) target := by
  simp [Call.eval, Call.coordinates, blockAction]

private theorem blockAction_isometry {B W : Type} [Fintype B] [Fintype W]
    (f : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B) : Isometry (blockAction (W := W) f) := by
  apply Isometry.of_dist_eq
  intro x y
  have perSpectator (w : W) :
      (∑ b, dist (f (slice x w) b) (f (slice y w) b) ^ 2) =
        ∑ b, dist (x (b, w)) (y (b, w)) ^ 2 := by
    have eq := f.isometry.dist_eq (slice x w) (slice y w)
    simp only [EuclideanSpace.dist_eq] at eq
    exact (Real.sqrt_inj (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp eq
  simp only [EuclideanSpace.dist_eq, Fintype.sum_prod_type]
  apply congrArg Real.sqrt
  change (∑ b, ∑ w, dist (f (slice x w) b) (f (slice y w) b) ^ 2) =
    ∑ b, ∑ w, dist (x (b, w)) (y (b, w)) ^ 2
  rw [Finset.sum_comm (s := (Finset.univ : Finset B)), Finset.sum_comm (s := (Finset.univ : Finset B))]
  exact Finset.sum_congr rfl fun w _ => perSpectator w

private theorem blockAction_zero {B W : Type} [Fintype B]
    (f : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B) :
    blockAction (W := W) f 0 = 0 := by
  ext bw
  have h : slice (B := B) (0 : EuclideanSpace ℂ (B × W)) bw.2 = 0 := rfl
  change f (slice 0 bw.2) bw.1 = 0
  rw [h, map_zero]
  rfl

theorem Call.eval_isometry (call : Call library n) : Isometry call.eval :=
  (basisRelabel_isometry call.coordinates.symm).comp
    ((blockAction_isometry (library.action call.gate)).comp (basisRelabel_isometry call.coordinates))

theorem Call.eval_zero (call : Call library n) : call.eval 0 = 0 := by
  change basisRelabel call.coordinates.symm
    (blockAction (library.action call.gate) 0) = 0
  rw [blockAction_zero]
  rfl

theorem eval_isometry (gates : List (Call library n)) : Isometry (eval gates) := by
  induction gates with
  | nil => exact isometry_id
  | cons gate rest ih => exact ih.comp gate.eval_isometry

theorem eval_zero (gates : List (Call library n)) : eval gates 0 = 0 := by
  induction gates with
  | nil => rfl
  | cons gate rest ih =>
    change eval rest (gate.eval 0) = 0
    rw [gate.eval_zero, ih]

instance finiteCall [Finite G] : Finite (Call library n) :=
  Finite.of_injective (fun c : Call library n => (c.gate, c.order)) (by
    intro x y h
    cases x
    cases y
    obtain ⟨hG, hP⟩ := Prod.mk.inj h
    subst_vars
    rfl)

end NPOracle.QuantumQuery.GateCircuit
