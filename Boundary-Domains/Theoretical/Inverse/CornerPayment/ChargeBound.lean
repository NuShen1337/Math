import Statement.Inverse.CornerPayment.SlotCost
import Theoretical.Foundations.Tables.Endpoints

/-! # Uniform bounds for the strict and limiting coefficients -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)} {D : Scale (Square d)}

theorem graph_range (G : SimpleGraph (Fin n)) (F : Coeff) :
    0 ≤ strict F G.Adj ∧ strict F G.Adj ≤ soft F G.Adj ∧ soft F G.Adj ≤ n := by
  refine ⟨?_,strict_le_soft _ _,(soft_le_envelope _ _ one_pos).trans ?_⟩
  · have h₁ := (fits_zero F G.Adj 1 le_rfl).le_envelope Nat.one_pos
    exact le_trans (by unfold score; positivity) h₁
  · exact envelope_le zero_le_one fun _ _ P _ => by simpa using score_le P

end BoundaryDomains.Payment
