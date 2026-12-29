import Statement.Inverse.Obstruction.GateTerms
import Theoretical.Inverse.Obstruction.RingEval

/-! # Evaluating the signs, means and unitary pairs -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem sign_value (T : Table (GateVar I k) d) (v : I) :
    eval T (signTerm v) = signs T v := by
  rfl

theorem mean_value (T : Table (GateVar I k) d) (v : I) :
    eval T (gateMean v) = selection T v := by
  rw [gateMean,midpoint_eval,sign_value,eval,Rat.cast_one,one_smul]
  rfl

theorem slot_value (T : Table (GateVar I k) d) (v : I) (i j : Fin k) :
    eval T (slotTerm v i j) = slotMatrix T v i j := by
  rw [slotTerm,midpoint_eval]
  rfl

theorem zone_value (T : Table I d) (l : ℕ) (i j : Fin k) :
    eval T (.const (if i = j ∧ i.val < l then 1 else 0)) = zone (Square d) k l i j := by
  by_cases h : i=j
  · subst j
    rw [zone,diagonal_apply_eq]
    by_cases hi : i.val < l <;> simp [eval,hi]
  · simp [zone,eval,h]

end BoundaryDomains.RankRing
