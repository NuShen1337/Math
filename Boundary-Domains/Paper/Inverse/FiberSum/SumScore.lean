import Paper.Inverse.FiberSum.FiberMass

/-! # Summing the row budgets in the original dimension -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem sum_mass [Fintype V] [Fintype W] {P : Table (V × W) d} {Q : Table V d}
    (hs : ∀ v, score (fun w => P (v,w)) ≤ ((Q v).rank:ℝ)/d + 2*(Fintype.card W:ℝ)^2*z) :
    score P ≤ score Q + leakage V W*z := by
  have h := Finset.sum_le_sum (s:=univ) fun v _ => hs v
  rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul] at h
  simp only [score,totalRank,Fintype.sum_prod_type,Nat.cast_sum,Finset.sum_div,leakage,mul_assoc] at *
  exact h

end BoundaryDomains.Minimum
