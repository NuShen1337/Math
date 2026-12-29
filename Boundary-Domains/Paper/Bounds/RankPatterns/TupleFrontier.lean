import Paper.Bounds.RankPatterns.TotalSpectrum
import Theoretical.Bounds.RankPatterns.ClosedTuples
import Theoretical.Foundations.Coefficients.Density

/-! # Reading fixed-order optima and rational interiors from first windows -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

theorem field_closed (hF : F = .real ∨ F = .complex) :
    IsClosed {x | F.admits x} := by
  rcases hF with rfl|rfl
  · exact isClosed_eq Complex.continuous_im continuous_const
  · simp [Coeff.admits]

variable [Fintype V]

theorem at_window (hF : F = .real ∨ F = .complex) (hz : 0 ≤ z) :
    r ∈ feasible F E d z ↔ (∀ i, r i ≤ d) ∧ threshold F E d r ≤ z := by
  constructor
  · exact fun h => ⟨rank_box h,threshold_le hz h⟩
  · rintro ⟨hr,ht⟩
    obtain ⟨P,hP,hp⟩ := closed_at_threshold (field_closed hF) E hr
    exact ⟨P,hP.widen ht,hp⟩

theorem frontier (hF : F = .real ∨ F = .complex) (E : V → V → Prop)
    (d : ℕ) (hz : 0 ≤ z) :
    IsGreatest {m : ℕ | ∃ r : V → ℕ, (∀ i, r i ≤ d) ∧ threshold F E d r ≤ z ∧
      ∑ i, r i = m} (peakRank F E z d) ∧
      optimum F E d z = (peakRank F E z d:ℝ) / d := by
  refine ⟨⟨?_,?_⟩,optimum_eq_peakRank F E d hz⟩
  · obtain ⟨P,hP,hp⟩ := peakRank_attained F E d hz
    have h : (fun i => (P i).rank) ∈ feasible F E d z := ⟨P,hP,fun _ => rfl⟩
    exact ⟨_,rank_box h,threshold_le hz h,hp⟩
  · rintro m ⟨r,hr,hz',rfl⟩
    obtain ⟨P,hP,hp⟩ := (at_window hF hz).mpr ⟨hr,hz'⟩
    simpa [totalRank,hp] using hP.le_peakRank

theorem rational_sandwich (hz : 0 ≤ z) (hr : ∀ i, r i ≤ d) :
    (threshold .real E d r < z → r ∈ feasible .rational E d z) ∧
      (r ∈ feasible .rational E d z → threshold .real E d r ≤ z) := by
  constructor
  · intro ht
    obtain ⟨P,hP,hp⟩ := closed_at_threshold (field_closed (Or.inl rfl)) E hr
    obtain ⟨Q,hQ,hq⟩ := rational_table hP ht
    exact ⟨Q,hQ,fun i => (hq i).trans (hp i)⟩
  · rintro ⟨P,hP,hp⟩
    refine threshold_le hz ⟨P,hP.extend ?_,hp⟩
    rintro _ ⟨q,rfl⟩
    simp [Coeff.admits]

theorem rational_threshold (E : V → V → Prop) (hr : ∀ i, r i ≤ d) :
    threshold .rational E d r = threshold .real E d r := by
  refine le_antisymm ?_ (le_csInf (windows_nonempty .rational E hr) ?_)
  · have hn : 0 ≤ threshold .real E d r :=
      le_csInf (windows_nonempty .real E hr) (fun _ h => h.1)
    by_contra! h
    obtain ⟨z,hz,hu⟩ := exists_between h
    have hz' := hn.trans hz.le
    exact hu.not_ge (threshold_le hz' ((rational_sandwich hz' hr).1 hz))
  · intro z hz
    exact (rational_sandwich hz.1 hr).2 hz.2

end BoundaryDomains.Bounds.Patterns
