import Theoretical.Inverse.Switches.RestrictProgram

/-! # The limiting switch preserves each finite-order strict minimum -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

variable {W K : Type} [Fintype W] [DecidableEq W] [Fintype K]
  {G : K → Expr W} [Fintype J]

theorem limited_off (L : J → Expr V) (G : K → Expr W)
    (X : Table V d) (T : Table W d) :
    numerator (limitGate L G) 0 (switchTuple X 1 T) = numerator L 0 X := by
  rw [limited_charge,cut_charge]
  have he : switchTuple X 1 T ∘ Sum.inl = X := rfl
  simp [he,show switchTuple X 1 T (.inr none) = 1 from rfl,gate_off,numerator,badCount_at_zero]

theorem limited_price (F : Coeff) (L : J → Expr V) (hG : ∀ m, 0 < m → ∀ U : Table W m,
    Feasible .complex U → m ≤ numerator G 0 U) (d : ℕ) :
    price F (limitGate L G) d 0 = price F L d 0 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X,hx,hp⟩ := price_attained F L d 0
    refine (price_le _ _ (hx.switched_off (feasible_identity (V := W) F d))).trans_eq ?_
    rw [limited_off,hp]
  · obtain ⟨X,hx,hp⟩ := price_attained F (limitGate L G) d 0
    refine (price_le _ _ hx.main).trans ?_
    rw [← hp]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (limited_read L hG hx)) (by positivity)

theorem limited_best (F : Coeff) (L : J → Expr V) (hG : ∀ m, 0 < m → ∀ U : Table W m,
    Feasible .complex U → m ≤ numerator G 0 U) :
    best F (limitGate L G) 0 = best F L 0 := by
  unfold best
  simp only [limited_price F L hG]

end BoundaryDomains.Program
