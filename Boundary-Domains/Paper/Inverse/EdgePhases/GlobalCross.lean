import Paper.Inverse.EdgePhases.EdgeAccess
import Paper.Inverse.SharedScore.GlobalPrice

/-! # Saturating the graph with a different tolerance on each row -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} [Fintype J] [Fintype V] {F : Coeff} {m : ℕ} {z : ℝ}
variable {Y : BoundaryDomains.Table V m}

theorem calibrated_score (L : J → Row V) (hy : Feasible F Y)
    (hm : 0 < m) (hz : 0 ≤ z)
    (hn : ∀ j, ‖(L j).value Y‖ ≤ Real.sqrt (calibration (L j)) * z) :
    ∃ P : BoundaryDomains.Table (GlobalGraph L) (11*m),
      Fits .complex (globalEdge L) z P ∧ score P = globalQuota L := by
  let U : V → Forms.Frame m := fun v => ⟨Y v,(hy v).1⟩
  have h := standard_orthogonal m
  obtain ⟨P,hp,hw,ht,hf⟩ := graph_columns L U h
  let X := fun j => P (Wnode L j)
  have hu (j) : ‖P (Tnode L j) * X j‖ ≤ z := by
    unfold X
    rw [ht j,hw j,calibrated_edge (L j) h (tuple_feasible U)]
    have hpos : 0 < calibration (L j) := Nat.mul_pos (L j).positive (by omega)
    rw [div_le_iff₀ (by positivity),mul_comm z]
    exact hn j
  have hg := sharp_fits L P X hp (fun _ => hp.proj _) (fun _ => (hp.proj _).idem) hu hz
  have hr (j) : (X j).rank + 0 = m := by
    unfold X
    rw [hw j, Nat.add_zero]
    exact plane_rank ((L j).trail_iso h (tuple_feasible U))
  have hs := global_full L (P := P) (X := X) (fun _ => 0) hr hf
  simp only [Finset.sum_const_zero,Nat.mul_zero,Nat.add_zero] at hs
  exact ⟨_,copy_fits hg (globalName L),score_saturation (by positivity) hs⟩

end BoundaryDomains.Phase
