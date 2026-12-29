import Paper.Bounds.CertifiedFrames.RowStack

/-! # A finite accepting trace exists, and every accepting trace gives an exact algebraic factor -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem full_path (ha : Records A P) (hp : P.PosSemidef)
    (hf : ∀ u v, RealAlg (P u v)) (hr : P.rank = r) :
    ∃ t B, sweep r A t = some B := by
  induction r generalizing P A with
  | zero => exact ⟨fun i => Fin.elim0 i,_,rfl⟩
  | succ r ih =>
    obtain ⟨i,j,hj⟩ := pivot_available ha hp hr
    obtain ⟨hb,hb',he⟩ := pivot_result hp hf (pivot_positive ha hj)
    obtain ⟨t,B,ht⟩ := ih (sample_elimination ha hj) hb hb' (by omega)
    refine ⟨Fin.cons (i,j) t,prepend (factorColumn A i j) B,?_⟩
    simp [sweep,hj,ht]

theorem sweep_sound (ha : Records A P) (hp : P.PosSemidef)
    (hf : ∀ u v, RealAlg (P u v)) (hr : P.rank = r)
    {t : Trail d r} (h : sweep r A t = some B) :
    ∃ X : Block ℂ d r, Records B X ∧ (∀ u v, RealAlg (X u v)) ∧ X*Xᴴ = P := by
  induction r generalizing P A with
  | zero =>
    exact ⟨0,fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,
      by rw [Matrix.zero_mul]; exact (no_pivot hp hr).symm⟩
  | succ r ih =>
    let i := (t 0).1
    let j := (t 0).2
    by_cases hj : 0 < lower (A i i) j
    · rw [sweep,ite_eq_left hj,Option.map_eq_some_iff] at h
      obtain ⟨B',hb',rfl⟩ := h
      have hi := pivot_positive ha hj
      obtain ⟨hc,hc',he⟩ := pivot_result hp hf hi
      obtain ⟨X,hx,hf',hy⟩ := ih (sample_elimination ha hj) hc hc' (by omega) hb'
      exact ⟨firstColumn (normalized P i) X,prepend_records ha hj hx,
        prepend_algebraic hf hi hf',prepend_recovers hi hy⟩
    rw [sweep,ite_eq_right hj] at h
    contradiction

end BoundaryDomains.Bounds.FrameCode
