import Theoretical.Inverse.EffectiveOrder.IndexSums
import Statement.Inverse.Shortening.RunData
import Theoretical.Inverse.Averages.GateEval
import Theoretical.Inverse.Words.BundleLaws

/-! # The sum of a padded list of unitary pairs -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem blank_zero (X : Table V d) : midpoint blank X = 0 := by
  simp only [midpoint,blank,atom_neg,add_neg_cancel,smul_zero]

theorem sumPairs_append (X : Table V d) (L M : List (Duo V)) :
    sumPairs X (L++M) = sumPairs X L + sumPairs X M := by
  simp [sumPairs]

theorem sumPairs_replicate (X : Table V d) (p : Duo V) (n : ℕ) :
    sumPairs X (List.replicate n p) = (n:ℂ) • midpoint p X := by
  rw [sumPairs,List.map_replicate,List.sum_replicate,Nat.cast_smul_eq_nsmul]

theorem repeat_total (X : Table V d) (m : I → ℕ) (p : I → Duo V) (L : List I) :
    sumPairs X (L.flatMap fun i => List.replicate (m i) (p i)) =
      (L.map fun i => (m i:ℂ) • midpoint (p i) X).sum := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,sumPairs_append,sumPairs_replicate,ih,List.map_cons,List.sum_cons]

theorem padded_total [Fintype I] [IndexOrder I] (X : Table V d) (m : I → ℕ) (p : I → Duo V) :
    sumPairs X (padded m p) = ∑ i, (m i:ℂ) • midpoint (p i) X := by
  rw [padded,repeatBlocks,sumPairs_append,sumPairs_replicate,blank_zero,smul_zero,add_zero,
    repeat_total,sum_indices]

theorem padded_length [Fintype I] [IndexOrder I] (m : I → ℕ) (p : I → Duo V) :
    (padded m p).length = 2^depth m := by
  simp only [padded,List.length_append,repeatBlocks,List.length_flatMap,List.length_replicate,
    sum_indices]
  exact Nat.add_sub_of_le (Nat.le_pow_clog (by decide : 1 < 2) _)

end BoundaryDomains.Short
