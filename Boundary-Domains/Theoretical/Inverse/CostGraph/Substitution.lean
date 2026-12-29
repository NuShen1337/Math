import Theoretical.Inverse.CostGraph.Restriction
import Statement.Inverse.Repair.ChargesData

/-! # Replacing the private zeroth axis by the data projection -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {X : Table J d}

theorem substitute_fits (h : Fits F (sharpEdge L) z (Sum.elim P X)) (j : J) :
    Fits F (fun i k : Axis => i ≠ k) z (substitute L P X j) := by
  have hp := sharp_control h
  have hx : IsProjection (X j) := h.proj (.inr j)
  constructor
  · intro i
    rw [substitute]
    split
    · exact hx
    · exact hp.proj _
  · intro i
    rw [substitute]
    split
    · exact h.coeff (.inr j)
    · exact hp.coeff _
  · intro i k hn
    rw [substitute,substitute]
    split <;> split
    · exact (hn (by subst i k; rfl)).elim
    · rw [← l2_opNorm_conjTranspose,conjTranspose_mul,hx.hermitian,(hp.proj _).hermitian]
      exact data_product h j k (by assumption)
    · exact data_product h j i (by assumption)
    · exact hp.edge _ _ (Or.inl (Or.inl ⟨some (Wsite L j),i,k,hn,rfl,rfl⟩))

theorem replace_total (L : J → Row V) (P : Table (Node L) d) (X : Table J d) (j : J) :
    totalRank (substitute L P X j) + (P (Wnode L j)).rank =
      totalRank (P ∘ rail (some (Wsite L j))) + (X j).rank := by
  change totalRank (substitute L P X j) + (P (Wnode L j)).rank =
    totalRank (P ∘ otherAxis L j) + (X j).rank
  rw [totalRank,totalRank,← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Axis)),
    ← Finset.sum_erase_add _ (fun i => ((P ∘ otherAxis L j) i).rank) (Finset.mem_univ (0 : Axis))]
  have h : ∑ i ∈ Finset.univ.erase (0 : Axis), (substitute L P X j i).rank =
      ∑ i ∈ Finset.univ.erase (0 : Axis), ((P ∘ otherAxis L j) i).rank := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [substitute,ite_eq_right (Finset.mem_erase.mp hi).1]
    rfl
  rw [h,substitute,ite_eq_left rfl,Nat.add_right_comm]
  rfl

end BoundaryDomains.Compiler
