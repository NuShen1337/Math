import Statement.Inverse.Repair.ChargesData
import Statement.Inverse.SharedScore.GlobalData

/-! # How amplification changes each charged mark -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

theorem scaled_total [Fintype I] {T : Table I d} {S : Table I n}
    (h : ∀ i, (S i).rank = (T i).rank*k) : totalRank S = totalRank T*k := by
  simp only [totalRank,h,Finset.sum_mul]

theorem scaled_mark {R K : Type} {D : Layout R K} {T : Table (Site R K) d}
    {S : Table (Site R K) n} (he : n = d*k)
    (h : ∀ i, (S i).rank = (T i).rank*k) (b : Mark R K) :
    markLost D S b = markLost D T b*k := by
  have hu := scaled_total (S := S ∘ D.label b) (T := T ∘ D.label b)
    (k := k) (fun i => h _)
  rw [markLost,markLost,hu,Nat.sub_mul]
  exact congrArg (· - totalRank (T ∘ D.label b)*k) he

theorem scaled_missing {T : Table (Node L) n} (he : n = d*k)
    (h : ∀ i, (T i).rank = (P i).rank*k) (j : J) :
    missing L T j = missing L P j*k := by
  rw [missing,missing,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => scaled_mark he h _)

theorem scaled_global_loss [Fintype J] [Fintype V] {T : Table (Node L) n}
    (he : n = d*k) (h : ∀ i, (T i).rank = (P i).rank*k) :
    globalLoss L T = globalLoss L P*k := by
  rw [globalLoss,globalLoss,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => scaled_mark he h _)

end BoundaryDomains.Compiler
