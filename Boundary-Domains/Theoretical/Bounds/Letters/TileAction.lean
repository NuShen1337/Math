import Theoretical.Bounds.Letters.TileLaws
import Theoretical.Bounds.Letters.UnitFields
import Theoretical.Bounds.Calibration.UnitLaws

/-! # A feasible unitary tuple defines a representation of the chart -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem eval_action (hd : Feasible F D) (A : Terms H O) :
    Action F (productSystem A) (evaluate D) := by
  exact ⟨evaluate_field hd,evaluate_unit hd,rfl,fun _ _ _ => eval_law hd⟩

theorem plain_feasible {X : Table (Symbol H) s} {A : Terms H O} (h : Action F (productSystem A) X) :
    Feasible F (plain X) := by
  exact fun i => h.feasible (literal i false)

theorem negative {X : Table (Symbol H) s} {A : Terms H O} (h : Action F (productSystem A) X) (i : H) :
    X (literal i true) = (plain X i)ᴴ := by
  have he : X (literal i true) * plain X i = 1 :=
    (h.product _ _ _ (Or.inl ⟨i,rfl,rfl,rfl⟩)).trans h.unit
  have ht : plain X i * (plain X i)ᴴ = 1 := (h.basis (literal i false)).2
  calc
    _ = X (literal i true) * plain X i * (plain X i)ᴴ := by rw [mul_assoc,ht,mul_one]
    _ = _ := by rw [he,one_mul]

end BoundaryDomains.Bounds.Capacity
