import Statement.Inverse.GraphMinimum.PairedSlots
import Theoretical.Foundations.Corners.ResidualVertex

/-! # An assignment for any two tables with matching slot ranks -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem reflected_conjugate {U P : Square d} (hu : U ∈ unitary (Square d)) :
    U*Residual.reflect P*Uᴴ = Residual.reflect (U*P*Uᴴ) := by
  have h : U*Uᴴ=1 := (Unitary.mem_iff.mp hu).2
  rw [Residual.reflect,Residual.reflect,mul_sub,mul_one,mul_add,sub_mul,h,add_mul]

theorem zero_edges [Fintype I] {E : I → I → Prop} {P : Table I d}
    (hp : Fits .complex E z P) :
    edgeFees E (fun i => Residual.reflect (P i)) z = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  split
  · rename_i h
    rw [Residual.corrected_reflect (hp.proj _),Residual.corrected_reflect (hp.proj _)]
    exact badCount_zero (hp.edge _ _ h)
  · rfl

theorem rent_cases [Fintype I] {P : Table I d} (hp : ∀ i, IsProjection (P i))
    (hz : 0 ≤ z) :
    (z < 1 → totalRank P + rent (fun i => Residual.reflect (P i)) z = Fintype.card I * d) ∧
    (1 ≤ z → rent (fun i => Residual.reflect (P i)) z = 0) := by
  constructor
  · intro h
    rw [totalRank,rent,← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : I, d := Finset.sum_congr rfl fun i _ =>
        Residual.reflected_count false (hp i) hz h
      _ = _ := by simp
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rw [Residual.half_reflect]
    exact badCount_zero ((Residual.complement (hp i)).norm_le_one.trans h)

theorem rent_bound [Fintype I] {P : Table I d} (hp : ∀ i, IsProjection (P i))
    (hz : 0 ≤ z) :
    totalRank P + rent (fun i => Residual.reflect (P i)) z ≤ Fintype.card I*d := by
  have h0 := (rent_cases hp (le_refl (0 : ℝ))).1 one_pos
  exact (Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
    badCount_mono (Residual.half (Residual.reflect (P i))) le_rfl hz) _).trans h0.le

end BoundaryDomains.Minimum
