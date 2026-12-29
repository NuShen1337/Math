import Paper.Inverse.OrderWindow.FullWindow

/-! # The comparison holds for the infimum and the upper window is attained -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem fixed_threshold (h : ProfileLaw L G q a b) (F : Coeff) (hd : 0 < d) :
    a*L.profile d ≤ threshold F G q d ∧ threshold F G q d ≤ b*L.profile d ∧
      Reaches F G.Adj (b*L.profile d) q d := by
  have ht := (mul_pos h.upper_pos (profile_interval L hd).1).le
  have hu := h.upper F d hd
  let S := {z : ℝ | 0 ≤ z ∧ (q:ℝ) ≤ optimum F G.Adj d z}
  have hs : b*L.profile d ∈ S := ⟨ht,(reaches_iff hd ht).mp hu⟩
  exact ⟨le_csInf (show S.Nonempty from ⟨_,hs⟩)
    (fun _ hx => h.lower hx.1 ((reaches_iff hd hx.1).mpr hx.2)),
    csInf_le (show BddBelow S from ⟨0,fun _ hx => hx.1⟩) hs,hu⟩

theorem order_sufficient (h : ProfileLaw L G q a b) (F : Coeff)
    (hd : 0 < d) (ht : b*L.window d ≤ z) : Reaches F G.Adj z q (11*d) := by
  apply widen (h.upper F _ (by positivity))
  rwa [profile_multiple]

theorem order_required (h : ProfileLaw L G q a b)
    (hz : 0 ≤ z) (ht : z < a) (hf : Reaches F G.Adj z q d) :
    ∃ i, 0 < i ∧ d = 11*i ∧ a*L.window i ≤ z := by
  have he := h.lower hz hf
  by_cases hd : 11 ∣ d
  · obtain ⟨i,rfl⟩ := hd
    rw [profile_multiple] at he
    exact ⟨i,Nat.pos_of_mul_pos_left hf.1,rfl,he⟩
  rw [Curve.profile,ite_eq_right hd,mul_one] at he
  exact (ht.not_ge he).elim

theorem attainable (h : ProfileLaw L G q a b) (F : Coeff) (hz : 0 < z) :
    ∃ d, Reaches F G.Adj z q d := by
  obtain ⟨n,hn⟩ := ((window_limit L).eventually (ge_mem_nhds (div_pos hz h.upper_pos))).exists
  exact ⟨_,order_sufficient h F (by positivity : 0 < 2^n) ((le_div_iff₀' h.upper_pos).mp hn)⟩

end BoundaryDomains.Joint
