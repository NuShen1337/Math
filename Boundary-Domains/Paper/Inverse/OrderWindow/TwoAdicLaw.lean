import Paper.Inverse.OrderWindow.LeastPeriod

/-! # The least eventual period, including its odd factor -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem two_adic_law (h : ProfileLaw L G q a b) :
    let β := periodExponent (exponent L.p L.q)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff, ∃ k : ℕ,
      LeastPeriod (deficit F G.Adj z q) (11*2^k) ∧
      c*z^(-β) ≤ k ∧ (k:ℝ) ≤ C*z^(-β) := by
  dsimp only
  rw [time_exponent]
  let e := (L.m+1)⁻¹
  have he : 0 < e := inv_pos.mpr (add_pos L.m_positive one_pos)
  have ha := h.lower_pos
  have hb := h.upper_pos
  refine ⟨a^e/2,b^e+1,by positivity,by positivity,?_⟩
  filter_upwards [positive,small (half_pos ha),absorb_one he ha,grows he] with z hz hs ht hv F
  have hx := hs.trans_lt (half_lt_self ha)
  obtain ⟨g,hg,hg',hp,hd,hn⟩ := period_gcd hz.le (attainable h F hz)
  let M := ⌈b^e*z^(-e)⌉₊
  have hdiv : 11 ∣ g := by
    apply (hd 11).mpr
    intro d hf
    obtain ⟨i,_,rfl,_⟩ := order_required h hz.le hx hf
    exact dvd_mul_right _ _
  have hu : g ∣ 11*2^M := period_upper h hz
    ((Nat.le_ceil _).trans (le_add_of_nonneg_left zero_le_one)) ((hd g).mp dvd_rfl)
  obtain ⟨k,hk,rfl⟩ := exact_piece hdiv hu
  refine ⟨k,⟨hg,hg',hp⟩,?_,?_⟩
  · have hl := period_lower h hz hx hn
    unfold e at *
    linarith
  have hu' : (M:ℝ) < b^e*z^(-e)+1 := Nat.ceil_lt_add_one (by positivity)
  have hc : (k:ℝ) ≤ M := by exact_mod_cast hk
  change (k:ℝ) ≤ (b^e+1)*z^(-e)
  linarith

end BoundaryDomains.Joint
