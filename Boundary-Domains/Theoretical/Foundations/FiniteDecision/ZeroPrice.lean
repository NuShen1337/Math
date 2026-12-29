import Statement.Foundations.FiniteDecision.ElevenData
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Foundations.Costs.OptimalCut

/-! # Vanishing rank cost at a prescribed order -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype J]

theorem zero_cost (f : J → Expr V) (hd : 0 < d) :
    price F f d 0 = 0 ↔ HasModel F f d := by
  constructor
  · intro h
    obtain ⟨X,hx,he⟩ := price_attained F f d 0
    rw [h,div_eq_zero_iff] at he
    have hc := Nat.cast_eq_zero.mp (he.resolve_right (Nat.cast_ne_zero.mpr hd.ne'))
    refine ⟨X,hx,fun j => ?_⟩
    have ht := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => badCount (eval X (f i)) 0) (fun _ _ => Nat.zero_le _) |>.mp hc j
        (Finset.mem_univ _)
    rw [badCount_at_zero,Matrix.rank,← Matrix.toLin'_apply',Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot] at ht
    exact toLin'.injective (ht.trans (map_zero _).symm)
  · rintro ⟨X,hx,he⟩
    apply le_antisymm _ (price_nonneg F f d 0)
    refine (price_le f 0 hx).trans ?_
    simp only [numerator,he,badCount_zero (norm_zero.le),Finset.sum_const_zero,
      Nat.cast_zero,zero_div,le_refl]

end BoundaryDomains.FiniteTest
