import Theoretical.Inverse.CostGraph.LossSums
import Theoretical.Inverse.GraphScore.SharpRanks

/-! # Integer score accounting with a positive margin -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

theorem data_sum [Fintype J] (P : Table (Node L) d) (X : Table J d) (m r : ℕ)
    (h : ∀ j, (X j).rank ≤ m + r*missing L P j) :
    totalRank X ≤ Fintype.card J * m + r*totalLoss L P := by
  apply (Finset.sum_le_sum fun j _ => h j).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum]
  exact le_rfl

theorem sharp_margin [Fintype J] (B r : ℕ) {P : Table (Node L) (11*m)} {X : Table J (11*m)}
    (hb : 11*r ≤ B) (hx : ∀ j, (X j).rank ≤ m + r*missing L P j)
    (hc : ∀ b, totalRank (P ∘ (setup L).layout.label b) ≤ 11*m) :
    totalRank (Sum.elim P X ∘ sharpName L B) + (B-11*r) * totalLoss L P ≤
      quota L B * (11*m) := by
  have ht := data_sum P X m r hx
  have hl := lost_columns P hc
  rw [sharp_rank]
  calc
    _ ≤ B * totalRank (P ∘ occurrence L) + 11*(Fintype.card J*m + r*totalLoss L P) +
        (B-11*r) * totalLoss L P := by gcongr
    _ = B * (totalRank (P ∘ occurrence L) + totalLoss L P) + Fintype.card J*(11*m) := by
      rw [Nat.sub_mul]
      have he := Nat.sub_add_cancel (Nat.mul_le_mul_right (totalLoss L P) hb)
      have he' : 11 * (r*totalLoss L P) + (B*totalLoss L P-11*r*totalLoss L P) =
          B*totalLoss L P := by rw [← Nat.mul_assoc,add_comm];exact he
      rw [Nat.mul_add,add_assoc,add_assoc,he']
      ring
    _ = _ := by rw [hl,quota];ring

end BoundaryDomains.Compiler
