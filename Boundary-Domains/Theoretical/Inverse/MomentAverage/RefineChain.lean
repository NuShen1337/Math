import Theoretical.Inverse.MomentAverage.SlotComparison

/-! # Refining a finite chain of projections at prescribed trace values -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem FiniteFactor.trace_order (F : FiniteFactor τ)
    (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : P ≤ Q ∨ Q ≤ P) (ht : (τ P).re ≤ (τ Q).re) : P ≤ Q :=
  h.elim id fun h' => (F.trace_proj_eq hq hp h' ht).symm.le

theorem FiniteFactor.extend_chain (F : FiniteFactor τ)
    (s : Finset R) (hz : 0 ∈ s) (hu : 1 ∈ s)
    (hp : ∀ P ∈ s, IsStarProjection P) (hc : ∀ P ∈ s, ∀ Q ∈ s, P ≤ Q ∨ Q ≤ P)
    (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ 1) :
    ∃ X, IsStarProjection X ∧ (τ X).re = t ∧ ∀ P ∈ s, P ≤ X ∨ X ≤ P := by
  have h0 : (τ 0).re = 0 := by simpa using congrArg Complex.re (F.normalized 0)
  have h1 : (τ 1).re = 1 := by simpa using congrArg Complex.re (F.normalized 1)
  obtain ⟨P,hP,hmax⟩ := exists_max_image (s.filter fun i => (τ i).re ≤ t)
    (fun i => (τ i).re) ⟨0,mem_filter.mpr ⟨hz,h0.trans_le ht⟩⟩
  obtain ⟨Q,hQ,hmin⟩ := exists_min_image (s.filter fun i => t ≤ (τ i).re)
    (fun i => (τ i).re) ⟨1,mem_filter.mpr ⟨hu,hb.trans_eq h1.symm⟩⟩
  obtain ⟨p,hl⟩ := mem_filter.mp hP
  obtain ⟨q,hr⟩ := mem_filter.mp hQ
  have h := F.trace_order (hp _ p) (hp _ q) (hc _ p _ q) (hl.trans hr)
  obtain ⟨X,hx,ha,hb,ht⟩ := F.projection_between (hp _ p) (hp _ q) h hl hr
  refine ⟨X,hx,ht,fun A hA => ?_⟩
  rcases le_total (τ A).re t with hm|hm
  · exact .inl ((F.trace_order (hp _ hA) (hp _ p) (hc _ hA _ p)
      (hmax _ (mem_filter.mpr ⟨hA,hm⟩))).trans ha)
  exact .inr (hb.trans (F.trace_order (hp _ q) (hp _ hA) (hc _ q _ hA)
    (hmin _ (mem_filter.mpr ⟨hA,hm⟩))))

theorem FiniteFactor.refine_chain (F : FiniteFactor τ)
    (s : Finset R) (hz : 0 ∈ s) (hu : 1 ∈ s)
    (hp : ∀ P ∈ s, IsStarProjection P) (hc : ∀ P ∈ s, ∀ Q ∈ s, P ≤ Q ∨ Q ≤ P)
    (T : Finset ℝ) (ht : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 1) :
    ∃ u : Finset R, s ⊆ u ∧ (∀ P ∈ u, IsStarProjection P) ∧
      (∀ P ∈ u, ∀ Q ∈ u, P ≤ Q ∨ Q ≤ P) ∧ ∀ t ∈ T, ∃ P ∈ u, (τ P).re = t := by
  induction T using Finset.induction_on with
  | empty => exact ⟨s,Subset.rfl,hp,hc,by simp⟩
  | @insert t T h ih =>
    obtain ⟨u,hs,hp',hc',hw⟩ := ih fun t ht' => ht t (mem_insert_of_mem ht')
    obtain ⟨hl,hr⟩ := ht t (mem_insert_self _ _)
    obtain ⟨X,hx,he,ha⟩ := F.extend_chain u (hs hz) (hs hu) hp' hc' t hl hr
    refine ⟨insert X u,fun _ h => mem_insert_of_mem (hs h),?_,?_,?_⟩
    · simp only [forall_mem_insert]
      exact ⟨hx,hp'⟩
    · intro A hA B hB
      rcases mem_insert.mp hA with rfl|hAu <;> rcases mem_insert.mp hB with rfl|hBu
      · exact Or.inl le_rfl
      · exact (ha _ hBu).symm
      · exact ha _ hAu
      exact hc' _ hAu _ hBu
    · intro a h
      rcases mem_insert.mp h with rfl|h
      · exact ⟨X,mem_insert_self _ _,he⟩
      obtain ⟨Y,hy,hy'⟩ := hw a h
      exact ⟨Y,mem_insert_of_mem hy,hy'⟩

end BoundaryDomains.Tracial
