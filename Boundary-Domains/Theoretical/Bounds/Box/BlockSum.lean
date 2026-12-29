import Theoretical.Bounds.Box.BoxBasis

/-! # Coordinates and cross products of stacked columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable [Fintype I]

theorem Box.coord (h : Box F Z) (f : I → Square s) (i : I) :
    (Z i)ᴴ * pack Z f = f i := by
  rw [pack,Matrix.mul_sum,sum_eq_single i]
  · rw [← Matrix.mul_assoc,h.iso,Matrix.one_mul]
  · intro j _ hn
    rw [← Matrix.mul_assoc,h.gram,ite_eq_right (Ne.symm hn),Matrix.zero_mul]
  · simp

theorem Box.product (h : Box F Z) (f g : I → Square s) :
    (pack Z f)ᴴ * pack Z g = ∑ i, (f i)ᴴ * g i := by
  calc
    _ = (∑ i, Z i * f i)ᴴ * pack Z g := rfl
    _ = _ := by
      rw [conjTranspose_sum,Matrix.sum_mul]
      exact sum_congr rfl fun i _ => by rw [conjTranspose_mul,Matrix.mul_assoc,h.coord]

theorem Box.rebuild (h : Box F Z) {T : Block ℂ d n} {X : Block ℂ s n}
    (ht : ∀ i, (Z i)ᴴ * T = f i * X) : T = pack Z f * X := by
  rw [pack,Matrix.sum_mul]
  calc
    T = (∑ i, plane (Z i))*T := by rw [h.cover,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul]
      exact sum_congr rfl fun i _ => by rw [plane,Matrix.mul_assoc,ht,Matrix.mul_assoc]

theorem Box.stack_entries (h : Box F Z) (hf : ∀ i, Entries F (f i)) :
    Entries F (pack Z f) := by
  exact Entries.sum univ (fun i _ => (h.field i).mul (hf i))

end BoundaryDomains.Bounds.Panels
