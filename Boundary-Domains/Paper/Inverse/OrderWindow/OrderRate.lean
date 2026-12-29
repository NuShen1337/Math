import Paper.Inverse.OrderWindow.WindowTerms
import Theoretical.Inverse.OrderWindow.TimePower

/-! # Least orders at full score, with constants common to the four fields -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem dyadic_hit (h : ProfileLaw L G q a b) (F : Coeff) (hz : 0 < z) :
    ∃ D, Reaches F G.Adj z q D ∧
      log (D:ℝ) ≤ log 11 + b^(L.m⁻¹)*z^(-L.m⁻¹) + log 2 := by
  let x := b^(L.m⁻¹)*z^(-L.m⁻¹)
  let n := ⌈x/log 2⌉₊
  have hb := h.upper_pos
  have hl := log_two_pos
  have hn : x ≤ n*log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hu : (n:ℝ) < x/log 2 + 1 := Nat.ceil_lt_add_one (by unfold x;positivity)
  have hr : (n:ℝ)*log 2 < x+log 2 := by
    have hm := mul_lt_mul_of_pos_right hu hl
    rwa [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at hm
  refine ⟨11*2^n,order_sufficient h F (by positivity) ?_,?_⟩
  · rw [weight_at_power,height_iff L hz (by positivity) hb,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact hn.trans (le_add_of_nonneg_left zero_le_one)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,
    log_mul (by norm_num) (by positivity),log_pow,add_assoc]
  exact add_le_add le_rfl hr.le

theorem log_orders (h : ProfileLaw L G q a b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
      ∃ d : ℕ, Minimum F G.Adj z q d ∧ c*z^(-exponent L.p L.q) ≤ log d ∧
        log d ≤ C*z^(-exponent L.p L.q) := by
  have ha := h.lower_pos
  have hb := h.upper_pos
  have hm := inv_pos.mpr L.m_positive
  have hl : 0 < log 11 := log_pos (by norm_num)
  have hl' := log_two_pos
  refine ⟨a^(L.m⁻¹)/2,log 11+b^(L.m⁻¹)+log 2,by positivity,by positivity,?_⟩
  filter_upwards [positive,small (half_pos ha),absorb_one hm ha,grows hm] with z hz hs hh hg F
  obtain ⟨D,hu,hv⟩ := dyadic_hit h F hz
  obtain ⟨d,hd,hk⟩ := hu.exists_minimum
  have hd' := hk.hit.1
  have hD := log_le_log (by positivity : (0:ℝ)<d) (by exact_mod_cast hd : (d:ℝ) ≤ D)
  rw [exponent_eq]
  refine ⟨d,hk,?_,?_⟩
  · obtain ⟨i,hi,rfl,he⟩ := order_required h hz.le (hs.trans_lt (half_lt_self ha)) hk.hit
    have hr := (height_iff L hz hi ha).mp
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le).trans he)
    have hx := log_le_log (by positivity : (0:ℝ) < i)
      (by exact_mod_cast (show i ≤ 11*i by omega) : (i:ℝ) ≤ (↑(11*i:ℕ):ℝ))
    linarith
  linarith only [hv,hD,mul_le_mul_of_nonneg_left hg hl.le,
    mul_le_mul_of_nonneg_left hg hl'.le]

end BoundaryDomains.Joint
