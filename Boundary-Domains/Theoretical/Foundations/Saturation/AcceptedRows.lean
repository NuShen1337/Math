import Theoretical.Foundations.Saturation.QuestionRows
import Theoretical.Foundations.Costs.Penalty
import Theoretical.Foundations.Corners.JoinTables

/-! # Converting a directed repair into a strict table on the simple graph -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

variable {K : Table (Fin m × Fin n) d}

theorem anchored_proj (h : ∀ u, IsProjection (K u)) (i) : IsProjection (anchored K i) := by
  cases i with
  | none => exact projection_one _
  | some u => exact h u

theorem test_zero (hp : ∀ u, IsProjection (K u))
    (hrow : ∀ x a b, a ≠ b → K (x,a) * K (x,b) = 0)
    (hbad : ∀ u v, G.forbidden u v → K u * K v = 0)
    (u v : Node m n) (hne : u ≠ v) (he : G.test u v) : anchored K u * anchored K v = 0 := by
  rcases v with _|⟨y,b⟩
  · cases u <;> exact he.elim
  rcases u with _|⟨x,a⟩
  · have hh := hbad (y,b) (y,b) he
    rw [(hp _).idem] at hh
    exact (Matrix.one_mul _).trans hh
  · rcases he with rfl|hy
    · exact hrow _ _ _ (fun e => hne (by rw [e]))
    · exact hbad _ _ hy

theorem anchor_fits (hp : ∀ u, IsProjection (K u))
    (hrow : ∀ x a b, a ≠ b → K (x,a) * K (x,b) = 0)
    (hbad : ∀ u v, G.forbidden u v → K u * K v = 0) :
    Fits .complex G.graph.Adj 0 (anchored K) := by
  refine ⟨anchored_proj hp,fun _ _ _ => trivial,fun u v h => ?_⟩
  rcases h with ⟨hne,h|h⟩
  · rw [test_zero hp hrow hbad _ _ hne h,norm_zero]
  · rw [norm_reverse (anchored_proj hp _) (anchored_proj hp _),
      test_zero hp hrow hbad _ _ hne.symm h,norm_zero]

theorem strict_rows (hM : Measurement M) (h : Fits .complex G.forbidden 0 K)
    (hs : ∀ u, flat M u * K u = K u) : Fits .complex G.graph.Adj 0 (anchored K) := by
  refine anchor_fits h.proj ?_ (fun _ _ e => h.strictEdge e)
  intro x a b hab
  have h₁ := ((hM.clique x).proj a).reverse (h.proj (x,a)) (hs (x,a))
  have h₂ : M x b * K (x,b) = K (x,b) := hs (x,b)
  calc
    _ = K (x,a) * M x a * (M x b * K (x,b)) := by rw [h₁,h₂]
    _ = 0 := by rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (M x b),
      (hM.clique x).orth _ _ hab,zero_mul,mul_zero]

end BoundaryDomains.Saturation
