import Statement.Inverse.Separable.NearData
import Theoretical.Inverse.TraceMetric.ProbeBounds

/-! # Choosing points in the operator ball from rational neighborhoods -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem ball_net (F : FiniteFactor τ) (S : Set R) (hs : S.Countable)
    (P : Set R) (hp : (0:R) ∈ P) (hd : ∀ X ∈ P, Nearby τ S X) :
    ∃ T : ℕ → R, (∀ n, T n ∈ P) ∧
      ∀ X ∈ P, ∀ ε : ℝ, 0 < ε → ∃ n, squareTwo τ (X-T n) < ε := by
  have h (Y : R) (r : ℚ) : ∃ Z ∈ P, (∃ A ∈ P, lengthTwo τ (Y-A) < (r:ℝ)) →
      lengthTwo τ (Y-Z) < (r:ℝ) := by
    by_cases ha : ∃ A ∈ P, lengthTwo τ (Y-A) < (r:ℝ)
    · obtain ⟨A,ha,he⟩ := ha
      exact ⟨A,ha,fun _ => he⟩
    · exact ⟨0,hp,fun he => (ha he).elim⟩
  choose Z hz he using h
  let D := insert 0 (⋃ Y ∈ S, Set.range (Z Y))
  have hc : D.Countable := (hs.biUnion fun Y _ => Set.countable_range (Z Y)).insert 0
  obtain ⟨T,ht⟩ := hc.exists_eq_range ⟨0,Set.mem_insert _ _⟩
  refine ⟨T,fun n => ?_,fun X hx ε hε => ?_⟩
  · have hh : T n ∈ D := ht.symm ▸ Set.mem_range_self n
    rcases Set.mem_insert_iff.mp hh with h0|hh
    · rwa [h0]
    obtain ⟨Y,hy⟩ := Set.mem_iUnion.mp hh
    obtain ⟨_,r,hr⟩ := Set.mem_iUnion.mp hy
    rw [← hr]
    exact hz Y r
  · obtain ⟨r,hr,hu⟩ := exists_rat_btwn (half_pos (Real.sqrt_pos.mpr hε))
    obtain ⟨Y,hy,ha⟩ := hd X hx _ hr
    have hm : Z Y r ∈ D := Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr
      ⟨Y,Set.mem_iUnion.mpr ⟨hy,r,rfl⟩⟩)
    obtain ⟨n,hn⟩ := (show Z Y r ∈ Set.range T by rwa [← ht])
    have hk := he Y r ⟨X,hx,by rwa [F.length_diff]⟩
    have hb := F.through X Y (Z Y r)
    refine ⟨n,?_⟩
    rw [hn,← F.length_sq,← Real.sq_sqrt hε.le]
    exact pow_lt_pow_left₀ (by linarith) (nonneg_length _ _) (by decide)

end BoundaryDomains.Tracial
