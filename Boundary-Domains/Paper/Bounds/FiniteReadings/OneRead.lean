import Paper.Bounds.Observation.TimeEstimate

/-! # A one-trajectory expression for the difference of suprema -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Flow Spectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} [Fintype V] {E : V → V → Prop} {T : ℝ}

theorem single_loss [Nonempty V] (hL : ∀ i, ¬ E i i) (hT : 0 ≤ T) :
    unadjusted E T - corrected E T =
      sInf (Set.range fun v : Trial E => unadjusted E T-v.toRun.reading T +
        v.toRun.reading T*v.penalty T/(1+v.penalty T)) := by
  obtain ⟨v,_,_⟩ := trial_cap hL one_pos
  let b := unadjusted E T
  have h (x : Trial E) : unadjusted E T-x.toRun.reading T +
      x.toRun.reading T*x.penalty T/(1+x.penalty T) = b-x.adjusted T := by
    have hp : 0 < 1+x.penalty T := by have := x.penalty_nonneg hT; positivity
    unfold b Trial.adjusted
    field_simp
    ring
  simp only [h]
  let D := Set.range (fun x : Trial E => b-x.adjusted T)
  have hd : ∀ x ∈ D, b-corrected E T ≤ x := by
    rintro _ ⟨x,rfl⟩
    exact sub_le_sub le_rfl (x.le_corrected hT)
  refine le_antisymm (le_csInf ⟨_,v,rfl⟩ hd) ?_
  rw [le_sub_comm]
  refine csSup_le ⟨_,v,rfl⟩ ?_
  rintro _ ⟨x,rfl⟩
  exact le_sub_comm.mp (csInf_le ⟨_,hd⟩ (show b-x.adjusted T ∈ D from ⟨x,rfl⟩))

theorem scalar_balanced {P : Table V 1} (hp : ∀ i, IsProjection (P i)) :
    ∀ i, mass P*P i = score P • P i := by
  have he : mass P = score P • (1 : Square 1) := by
    ext i j
    fin_cases i
    fin_cases j
    have h := trace_mass hp
    have hs := mass_star (fun i => (hp i).hermitian)
    have hx := congrArg (fun A : Square 1 => (A 0 0).im) hs
    simp [Matrix.trace,Matrix.diag] at h
    simp at hx
    apply Complex.ext
    · simpa [score] using h
    · simp [score]
      linarith
  intro i
  rw [he,Matrix.smul_mul,Matrix.one_mul]

end BoundaryDomains.Bounds.Budget
