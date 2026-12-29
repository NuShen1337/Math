import Paper.Inverse.OrderWindow.WindowTerms
import Theoretical.Inverse.OrderWindow.TimePower
import Paper.Inverse.Assembly.Tolerance

/-! # Bounding the gcd by consecutive large multiples -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem period_upper (h : ProfileLaw L G q a b) (hz : 0 < z)
    (hk : b^((L.m+1)⁻¹)*z^(-(L.m+1)⁻¹) ≤ 1+k)
    (hdiv : ∀ d, Reaches F G.Adj z q d → n ∣ d) : n ∣ 11*2^k := by
  have hb := h.upper_pos
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((height_limit L).eventually (ge_mem_nhds (div_pos hz hb)))
  have hm (m : ℕ) (hh : N < m) : n ∣ 11*2^k*m := by
    rw [mul_assoc]
    apply hdiv
    have h₀ : 0 < m := by omega
    have hd : 0 < 2^k*m := by positivity
    apply order_sufficient h F hd
    rw [Curve.window,mul_max_of_nonneg _ _ hb.le,max_le_iff]
    refine ⟨(le_div_iff₀' hb).mp (hN _ (hh.le.trans (Nat.le_mul_of_pos_left m
      (by positivity)))),(depth_iff L hz _ hb).mpr ?_⟩
    have hu := (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp
      (dvd_mul_right (2^k) m)
    exact hk.trans (add_le_add le_rfl (by exact_mod_cast hu))
  apply (Nat.dvd_add_right (hm (N+1) (by omega))).mp
  rw [← Nat.mul_succ]
  exact hm _ (by omega)

theorem exact_piece {g : ℕ} (hg : 11 ∣ g) (hs : g ∣ 11*2^k) :
    ∃ i ≤ k, g = 11*2^i := by
  obtain ⟨v,rfl⟩ := hg
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 11) hs)
  exact ⟨i,hi,rfl⟩

theorem period_lower (h : ProfileLaw L G q a b) (hz : 0 < z) (hs : z < a)
    (he : ∃ N, ∀ d ≥ N, Reaches F G.Adj z q d ↔ 11*2^k ∣ d) :
    a^((L.m+1)⁻¹)*z^(-(L.m+1)⁻¹) ≤ 1+k := by
  obtain ⟨N,hN⟩ := he
  have hd : N ≤ 11*2^k*(2*N+1) :=
    (show N ≤ 2*N+1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hr := (hN _ hd).mpr (dvd_mul_right _ _)
  rw [mul_assoc] at hr
  obtain ⟨d,_,hh,hv⟩ := order_required h hz.le hs hr
  have he' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 11) hh
  subst d
  have hn : ¬ 2 ∣ 2*N+1 := by omega
  have hx := (depth_iff L hz _ h.lower_pos).mp
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) h.lower_pos.le).trans hv)
  rwa [Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hx

end BoundaryDomains.Joint
