import Paper.Inverse.Recovery.GlobalRecovery

/-! # One tuple in order d for all residuals of a table in order 11d -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

open Compiler Program

variable {V J : Type} [Fintype V] [Fintype J] {d : ℕ} {F : Coeff} {z : ℝ}

theorem residual_recovery (L : J → Row V) {T : Table (GlobalGraph L) (11*d)}
    (h : Fits F (globalEdge L) z T) (hz : 0 ≤ z) (ht : z ≤ 1/2^102) :
    ∃ Y : Table V d, Feasible .complex Y ∧
      totalRank T + 11*(∑ j, badCount ((L j).value Y) (2^107*z)) ≤ globalQuota L*(11*d) := by
  obtain ⟨W,hw,hr,_⟩ := representatives (E := sharpEdge L) (f := globalName L) hz h
  have he : Sum.elim (W ∘ Sum.inl) (W ∘ Sum.inr) = W := funext (by rintro (j|j) <;> rfl)
  rw [← he] at hw
  obtain ⟨U,hu⟩ := global_remainder (L := L) (m := d) hw hz ht
  rw [he] at hu
  have hr' : totalRank T ≤ totalRank (W ∘ globalName L) := Finset.sum_le_sum fun w _ => hr w
  refine ⟨tuple U,tuple_feasible U,?_⟩
  exact (Nat.add_le_add_right hr' _).trans ((Nat.le_add_right _ _).trans hu)

omit [Fintype V] in
theorem repeated_cost (L : Row V) (Y : Table V d) (k : ℕ) (z : ℝ) :
    shortCount (fun _ : Fin k => L) Y z = k * badCount (L.value Y) z := by
  simp [shortCount]

end BoundaryDomains.Bounds.Experiment
