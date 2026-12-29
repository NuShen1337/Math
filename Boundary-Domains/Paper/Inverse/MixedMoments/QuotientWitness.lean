import Paper.Inverse.MixedMoments.ScalarLift

/-! # Every self-adjoint source element admits a moment witness with one common length -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix Forms Tracial Program Filter Topology

open scoped Matrix Matrix.Norms.L2Operator

variable {w : Ultrafilter ℕ} {t ε : ℚ}

theorem source_witness (hw : (w:Filter ℕ) ≤ atTop) {H : Product (w:Filter ℕ)}
    (hH : star H = H) (hε : 0 < ε) (ht : ‖tau w H - (t:ℂ)‖ ≤ (ε:ℝ)/3) :
    ∃ (N : ℕ) (W V : Product (w:Filter ℕ)), 0 < N ∧
      W ∈ unitary (Product (w:Filter ℕ)) ∧ V ∈ unitary (Product (w:Filter ℕ)) ∧
      residual N t ε H W V = 0 := by
  obtain ⟨A,rfl,ha⟩ := hermitian_lift hH
  obtain ⟨b,hb⟩ := bounded_norm A
  obtain ⟨N,hN,hn⟩ := uniform_length b hε
  let T := fun n => 0 < n ∧ ‖mean (A.val n) - (t:ℂ)‖ ≤ 2*(ε:ℝ)/3
  have hT : ∀ᶠ n in (w:Filter ℕ), T n := by
    have h₀ : 0 < (ε:ℝ) := by positivity
    have hl := ((tau_limit w A).sub_const (t:ℂ)).norm
    have hj := hl.eventually (gt_mem_nhds (a:=2*(ε:ℝ)/3) (by linarith))
    filter_upwards [(eventually_gt_atTop 0).filter_mono hw,hj] with n hp hm
    exact ⟨hp,hm.le⟩
  have hU (n : ℕ) : ∃ W V : Frame n,
      T n → residual N t ε (A.val n) W.val V.val = 0 := by
    by_cases h : T n
    · let : NeZero n := ⟨h.1.ne'⟩
      obtain ⟨W,V,hv⟩ := finite_writer (H:=A.val n) (t:=t) (ha n) hε hN (hn _ (hb n)) h.2
      exact ⟨W,V,fun _ => hv⟩
    · exact ⟨1,1,fun ht => (h ht).elim⟩
  choose W V hv using hU
  obtain ⟨U,hu,hU'⟩ := unitary_seqs W
  obtain ⟨Y,hy,hY'⟩ := unitary_seqs V
  refine ⟨N,_,_,hN,hU' _,hY' _,quotient_residual A U Y ?_⟩
  filter_upwards [hT] with n h
  rw [hu n,hy n]
  exact hv n h

end BoundaryDomains.Moment
