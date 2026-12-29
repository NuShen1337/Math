import Theoretical.Foundations.Alternation.OrthogonalFamily

/-! # Cohomomorphisms fold projection tables at the same order -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

theorem reflect_clash (f : Gᶜ →g Hᶜ) {u v : V} (h : f u = f v ∨ H.Adj (f u) (f v)) :
    u = v ∨ G.Adj u v := by
  by_contra! hc
  have hm := (H.compl_adj _ _).mp (f.map_adj ((G.compl_adj _ _).mpr hc))
  exact h.elim hm.1 hm.2

variable [Fintype V]

theorem fiber_eq {f : V → W} {i : W} {u : V} (h : u ∈ fiber f i) : f u = i :=
  (mem_filter.mp h).2

theorem fiber_pair (f : Gᶜ →g Hᶜ) {i : W} {u v : V}
    (hu : u ∈ fiber f i) (hv : v ∈ fiber f i) (hne : u ≠ v) : G.Adj u v :=
  (reflect_clash f (.inl ((fiber_eq hu).trans (fiber_eq hv).symm))).resolve_left hne

theorem fiber_edge (f : Gᶜ →g Hᶜ) {i j : W} {u v : V} (e : H.Adj i j)
    (hu : u ∈ fiber f i) (hv : v ∈ fiber f j) : G.Adj u v := by
  have h : H.Adj (f u) (f v) := by rw [fiber_eq hu,fiber_eq hv]; exact e
  exact (reflect_clash f (.inr h)).resolve_left (fun he => h.ne (congrArg f he))

theorem push_fits (f : Gᶜ →g Hᶜ) {P : Table V d} (hp : Fits F G.Adj 0 P) :
    Fits F H.Adj 0 (foldTable f P) := by
  refine ⟨fun i => family_projection (fun v _ => hp.proj v)
    (fun _ hu _ hv h => hp.strictEdge (fiber_pair f hu hv h)),
    fun i => family_entries hp.coeff (fiber f i),?_⟩
  intro i j h
  have he : foldTable f P i * foldTable f P j = 0 :=
    family_cross (fun _ hu _ hv => hp.strictEdge (fiber_edge f h hu hv))
  simp [he]

theorem push_rank [Fintype W] (f : Gᶜ →g Hᶜ) {P : Table V d} (hp : Fits F G.Adj 0 P) :
    totalRank (foldTable f P) = totalRank P := by
  apply Eq.trans _ (sum_fiberwise univ f (fun v => (P v).rank))
  exact sum_congr rfl fun _ _ => family_rank (fun v _ => hp.proj v)
    (fun _ hu _ hv h => hp.strictEdge (fiber_pair f hu hv h))

theorem push_measurements [Fintype W] (f : Gᶜ →g Hᶜ) {P : Fin t → Table V d}
    (hp : Measurements F G P) : Measurements F H (fun a => foldTable f (P a)) := by
  refine ⟨fun a i => family_projection (fun v _ => hp.proj a v)
    (fun u _ v _ => hp.disjoint a u v),fun a i => family_entries (hp.coeff a) (fiber f i),
    fun a => (sum_fiberwise univ f (P a)).trans (hp.row a),?_,?_⟩
  · intro a i j h
    refine family_cross fun u hu v hv => hp.disjoint a u v ?_
    exact fun he => h ((fiber_eq hu).symm.trans ((congrArg f he).trans (fiber_eq hv)))
  · intro a b hab i j hc
    refine family_cross fun u hu v hv => hp.cross a b hab u v (reflect_clash f ?_)
    rw [fiber_eq hu, fiber_eq hv]
    exact hc

end BoundaryDomains.Flips
