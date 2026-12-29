import Theoretical.Foundations.FiniteTest.EncodeOrder
import Theoretical.Foundations.Tables.DirectSum

/-! # An exact numerator by two neighboring rational thresholds -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem finite_search (h : RealDecision) (real : Bool) :
    ∃ f : Order → ℚ, Run Zero f ∧
      ∀ (T : Graph) (d : ℕ) (z : ℚ), 0 < d → 0 ≤ z →
        (f (T,d,z) : ℝ) = optimum (field real) T.G.Adj d z := by
  let E (p : Order × ℕ) := ZeroExists
    (formula real p.1.1 p.1.2.1 p.1.2.2 (p.2 / (p.1.2.1:ℚ)))
  have hd : Run Zero (fun p : Order × ℕ => p.1.2.1) := Run.fst.right.left
  have hz : Run Zero (fun p : Order × ℕ => p.1.2.2) := Run.fst.right.right
  have he : Computes Zero E := Computes.comp h
    (emit_formula real Run.fst.left hd hz (Run.snd.toRat.qdiv hd.toRat))
  have hl (T : Graph) (d : ℕ) (z : ℚ) (m : ℕ) (h₁ : 0 < d) (h₂ : 0 ≤ z) :
      E ((T,d,z),m) ↔ m ≤ peakRank (field real) T.G.Adj z d := by
    change ZeroExists (formula real T d z ((m:ℚ)/d)) ↔ _
    rw [formula_iff real T h₁ h₂, optimum_eq_peakRank _ _ _ (show 0 ≤ (z:ℝ) by exact_mod_cast h₂)]
    simp only [Rat.cast_div,Rat.cast_natCast,div_le_div_iff_of_pos_right
      (show 0 < (d:ℝ) by exact_mod_cast h₁),Nat.cast_le]
  have hp := (((Run.const 0).nlt hd).and ((Run.const 0).qle hz)).imp
    (he.and (he.comp (Run.fst.pair Run.snd.succ)).not)
  have hh : ∀ p : Order, ∃ m, 0 < p.2.1 ∧ 0 ≤ p.2.2 →
      E (p,m) ∧ ¬E (p,m+1) := by
    rintro ⟨T,d,z⟩
    refine ⟨peakRank (field real) T.G.Adj z d,fun h => ?_⟩
    rw [hl _ _ _ _ h.1 h.2,hl _ _ _ _ h.1 h.2]
    exact ⟨le_rfl,Nat.not_succ_le_self _⟩
  obtain ⟨m,hm,hk⟩ := hp.select hh
  refine ⟨_,hm.toRat.qdiv Run.snd.left.toRat,fun T d z h₁ h₂ => ?_⟩
  have hv := hk (T,d,z) ⟨h₁,h₂⟩
  change E ((T,d,z),m (T,d,z)) ∧ ¬E ((T,d,z),m (T,d,z)+1) at hv
  rw [hl _ _ _ _ h₁ h₂,hl _ _ _ _ h₁ h₂] at hv
  have eq : m (T,d,z) = peakRank (field real) T.G.Adj z d := by omega
  rw [optimum_eq_peakRank _ _ _ (show 0 ≤ (z:ℝ) by exact_mod_cast h₂)]
  simp [eq]

end BoundaryDomains.FiniteTest
