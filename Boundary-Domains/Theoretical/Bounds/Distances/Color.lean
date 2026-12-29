import Statement.Bounds.Geometry.FrameData

/-! # Group neighborhoods and colors for the appended coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix

variable {K : Type} [RCLike K] {V W : Type*} {d R s Δ k : ℕ} {r : V → ℕ}

theorem group_rank_le (X : Frames K d r) (g : V → W) (C : W → Finset V)
    (hc : ∀ v, v ∈ C (g v)) (hs : ∀ w, (C w).card ≤ s)
    (hr : ∀ v, r v ≤ R) (w : W) : groupRank X g w ≤ s * R := by
  classical
  let I := (C w).sigma fun v => (Finset.univ : Finset (Fin (r v)))
  let f : ↥I → EuclideanSpace K (Fin d) := fun i =>
    WithLp.toLp 2 ((X i.val.1).col i.val.2)
  have hu : groupSpan X g w ≤ Submodule.span K (Set.range f) := by
    refine Submodule.span_mono ?_
    rintro x ⟨v,hv,j,rfl⟩
    have hi : (⟨v,j⟩ : Sigma (fun a => Fin (r a))) ∈ I := by
      exact Finset.mem_sigma.mpr ⟨by rw [← hv]; exact hc _,Finset.mem_univ _⟩
    exact ⟨⟨_,hi⟩,rfl⟩
  refine (Submodule.finrank_mono hu).trans ((finrank_range_le_card f).trans ?_)
  rw [Fintype.card_coe, Finset.card_sigma]
  simp only [Finset.card_univ,Fintype.card_fin]
  exact ((C w).sum_le_card_nsmul r R (fun v _ => hr v)).trans
    (by simpa using Nat.mul_le_mul_right R (hs w))

theorem group_neighborhoods (g : V → W) (C : W → Finset V) (N : V → Finset V)
    (E : Finset (V × V)) (hc : ∀ v, v ∈ C (g v)) (hs : ∀ w, (C w).card ≤ s)
    (hN : ∀ v, (N v).card ≤ Δ) (he : ∀ e ∈ E, e.1 ∈ N e.2 ∧ e.2 ∈ N e.1) :
    ∃ (S : W → Finset W) (T : Finset (W × W)), Covers S T ∧
      (∀ w, (S w).card ≤ 1+s*Δ) ∧ ∀ e ∈ E, (g e.1,g e.2) ∈ T := by
  classical
  let S := fun w => insert w (((C w).biUnion N).image g)
  let T := E.image fun e => (g e.1,g e.2)
  have hh (u v : V) (h : u ∈ N v) : g u ∈ S (g v) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem g
      (Finset.mem_biUnion.mpr ⟨v,hc v,h⟩))
  refine ⟨S,T,⟨fun w => Finset.mem_insert_self _ _,?_⟩,?_,fun e h =>
    Finset.mem_image_of_mem (fun x => (g x.1,g x.2)) h⟩
  · intro t h
    obtain ⟨e,hem,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hh _ _ (he e hem).1,hh _ _ (he e hem).2⟩
  · intro w
    have h := ((C w).card_biUnion_le_card_mul N Δ (fun v _ => hN v)).trans
      (Nat.mul_le_mul_right _ (hs w))
    exact (Finset.card_insert_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_image_le.trans h) _).trans_eq (Nat.add_comm _ _))

theorem group_load {f : W → ℕ} {S : W → Finset W} (hf : ∀ w, f w ≤ R)
    (hS : ∀ w, (S w).card ≤ 1+k) (w : W) :
    load f S w ≤ R * (1+k) := by
  refine ((S w).sum_le_card_nsmul f R (fun v _ => hf v)).trans ?_
  rw [smul_eq_mul,Nat.mul_comm R]
  exact Nat.mul_le_mul_right R (hS w)

/-- The set S may overestimate the neighbors. It is enough that it
contains the opposite endpoint in each orientation of the test. -/
theorem group_colors [Fintype W] {S : W → Finset W} {T : Finset (W × W)}
    (hc : Covers S T) (hS : ∀ w, (S w).card ≤ 1+k) :
    ∃ c : W → Fin (k+1), ∀ e ∈ T, e.1 ≠ e.2 → c e.1 ≠ c e.2 := by
  classical
  suffices h : ∀ A : Finset W, ∃ c : W → Fin (k+1),
      ∀ e ∈ T, e.1 ∈ A → e.2 ∈ A → e.1 ≠ e.2 → c e.1 ≠ c e.2 by
    obtain ⟨c,hc'⟩ := h Finset.univ
    exact ⟨c,fun e h => hc' e h (Finset.mem_univ _) (Finset.mem_univ _)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert a A ha ih =>
    obtain ⟨c,hc'⟩ := ih
    have hlt : (((S a).erase a).image c).card <
        (Finset.univ : Finset (Fin (k+1))).card := by
      apply lt_of_le_of_lt Finset.card_image_le
      rw [Finset.card_univ,Fintype.card_fin]
      have := Finset.card_erase_add_one (hc.1 a)
      have := hS a
      omega
    obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hn (u : W) (hu : u ≠ a) (h : u ∈ S a) : c u ≠ x := by
      intro he
      exact hx (Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨hu,h⟩,he⟩)
    refine ⟨Function.update c a x,?_⟩
    rintro ⟨u,v⟩ h hu hv huv
    change u ≠ v at huv
    change Function.update c a x u ≠ Function.update c a x v
    by_cases h₁ : u = a
    · subst u
      rw [Function.update_self,Function.update_of_ne huv.symm]
      exact (hn v huv.symm (hc.2 _ h).2).symm
    by_cases h₂ : v = a
    · subst v
      rw [Function.update_self,Function.update_of_ne h₁]
      exact hn u h₁ (hc.2 _ h).1
    rw [Function.update_of_ne h₁,Function.update_of_ne h₂]
    exact hc' _ h ((Finset.mem_insert.mp hu).resolve_left h₁)
      ((Finset.mem_insert.mp hv).resolve_left h₂) huv

end BoundaryDomains.Bounds
