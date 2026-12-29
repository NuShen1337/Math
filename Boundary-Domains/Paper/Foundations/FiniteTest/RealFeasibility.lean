import Theoretical.Foundations.FiniteTest.QueryMeaning
import Paper.Foundations.Resources.Stability

/-! # Finite real feasibility for an order cap -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {z : ℚ}

theorem cap_attained (T : Graph) (F : Coeff) (hk : 0 < k) (hz : 0 ≤ z) :
    ∃ d, 0 < d ∧ d ≤ k ∧ optimum F T.G.Adj d z = capped F T.G.Adj k z := by
  have h : (Finset.Icc 1 k).Nonempty := ⟨k,Finset.mem_Icc.mpr ⟨hk,le_rfl⟩⟩
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image (Finset.Icc 1 k)
    (fun i => optimum F T.G.Adj i z) h
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hd
  exact ⟨d,hl,hu,(optimum_le_capped F _ (by exact_mod_cast hz) hl hu).antisymm
    (capped_le hk fun i hi hi' => hm i (Finset.mem_Icc.mpr ⟨hi,hi'⟩))⟩

theorem caps_iff (real : Bool) (T : Graph) (hk : 0 < k) (hz : 0 ≤ z) (t : ℚ) :
    ZeroExists (capsFormula real T k z t) ↔ (t:ℝ) ≤ capped (field real) T.G.Adj k z := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := (any_zero _ _ _).mp hx
    have he := (formula_iff real T (Nat.succ_pos i.val) hz t).mp ⟨x,hi⟩
    exact he.trans (optimum_le_capped _ _ (by exact_mod_cast hz) (Nat.succ_pos i.val) i.isLt)
  · intro h
    obtain ⟨d,hd,hl,he⟩ := cap_attained T (field real) hk hz
    obtain ⟨x,hx⟩ := (formula_iff real T hd hz t).mpr (h.trans_eq he.symm)
    refine ⟨x,(any_zero x k (fun i => formula real T (i+1) z t)).mpr ⟨⟨d-1,by omega⟩,?_⟩⟩
    exact (show (formula real T (d-1+1) z t).evaluate x = 0 by rwa [Nat.sub_add_cancel hd])

end BoundaryDomains.FiniteTest
