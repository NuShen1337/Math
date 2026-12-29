import Statement.Inverse.Transfer.ExpressionData
import Theoretical.Inverse.RankIdeal.RankStar

/-! # Unital ring maps agree on rational coefficients -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem rational_value [Ring R] (c e : ℂ →+* R) (r : ℚ) : c (r:ℂ) = e (r:ℂ) := by
  have h : c.comp (Rat.castHom ℂ) = e.comp (Rat.castHom ℂ) := Subsingleton.elim _ _
  exact DFunLike.congr_fun h r

theorem polynomial_map {S : Type} [Ring R] [Ring S] [StarRing R] [StarRing S]
    (c : ℂ →+* R) (e : ℂ →+* S) (φ : R →+* S) (h : PreservesStar φ)
    (X : I → R) (f : Expr I) :
    φ (ringValue c X f) = ringValue e (fun v => φ (X v)) f := by
  induction f with
  | var i => rfl
  | const r => exact rational_value (φ.comp c) e r
  | add f g hf hg => rw [ringValue,ringValue,map_add,hf,hg]
  | mul f g hf hg => rw [ringValue,ringValue,map_mul,hf,hg]
  | adj f hf => rw [ringValue,ringValue,h,hf]

theorem unitary_map {S : Type} [Ring R] [Ring S] [StarRing R] [StarRing S]
    (φ : R →+* S) (h : PreservesStar φ) {x : R} (hx : x ∈ unitary R) :
    φ x ∈ unitary S := by
  obtain ⟨h₁,h₂⟩ := Unitary.mem_iff.mp hx
  exact Unitary.mem_iff.mpr ⟨by rw [← h,← map_mul,h₁,map_one],
    by rw [← h,← map_mul,h₂,map_one]⟩

end BoundaryDomains.RankRing
