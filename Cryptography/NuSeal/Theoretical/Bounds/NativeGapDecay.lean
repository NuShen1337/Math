import Theoretical.Bounds.NativeWorkScale

noncomputable section
namespace NuSeal.NativeWork
open WrapperResources Filter

/-- Real threshold used in the CCA2 conclusion and in the primitive gap promises. -/
def stretched (τ : ℝ) (n : ℕ) : ℝ := 1 / (2:ℝ) ^ ((n:ℝ)^τ)

theorem stretched_eq (τ : ℝ) (n : ℕ) : stretched τ n = (2:ℝ)^(-((n:ℝ)^τ)) := by
  rw [stretched, Real.rpow_neg (by norm_num), one_div]

def DecaysOn (covered : ℕ → Prop) (τ : ℝ) (gap : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, covered n → gap n ≤ stretched τ n

theorem stretched_antitone {τ : ℝ} (ht : 0 ≤ τ) {n m : ℕ} (h : n ≤ m) :
    stretched τ m ≤ stretched τ n := by
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) ht)

def dyadicDen (ξ : ℝ) (n : ℕ) : ℕ := 2 ^ ⌈(n:ℝ)^ξ⌉₊
def bitDen (ξ : ℝ) (n : ℕ) := 4*(n+1)*dyadicDen ξ n

theorem den_pos (ξ : ℝ) (n : ℕ) : 0 < dyadicDen ξ n := by unfold dyadicDen; positivity
theorem bitDen_pos (ξ : ℝ) (n : ℕ) : 0 < bitDen ξ n := by
  unfold bitDen
  exact Nat.mul_pos (by positivity) (den_pos ξ n)

theorem dyadic_below (ξ : ℝ) (n : ℕ) : 1/(dyadicDen ξ n : ℝ) ≤ stretched ξ n := by
  apply one_div_le_one_div_of_le (by positivity)
  rw [dyadicDen, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

theorem scale_le_scale {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) : scale x n ≤ scale y n := by
  change n+2^_ ≤ n+2^_
  apply Nat.add_le_add_left
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.ceil_mono
  cases n with
  | zero => simp [Real.zero_rpow hx.ne', Real.zero_rpow (hx.trans_le hxy).ne']
  | succ n => exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) hxy

theorem within_dyadic {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Within (scale y) (dyadicDen x) :=
  ⟨⟨1,1⟩, fun n => by
    have h := (show dyadicDen x n ≤ scale x n from Nat.le_add_left _ _).trans (scale_le_scale hx hxy n)
    simp [Monomial.eval]; omega⟩

theorem within_bitDen {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Within (scale y) (bitDen x) :=
  (Within.of_poly (le_scale y) (show PolynomiallyBounded (fun n : ℕ => 4*(n+1)) from
    ⟨⟨4,1⟩,fun n => by simp [Monomial.eval]⟩)).mul (within_dyadic hx hxy)

/-- Honest polynomial factors and the reciprocal threshold can both be paid
from a primitive gap exponent strictly larger than the threshold exponent. -/
theorem negligible_weighted {ξ τ : ℝ} (hξ : 0 < ξ) (hlt : ξ < τ) {B : ℕ → ℕ}
    (hB : Within (scale ξ) B) : Negligible (fun n => (B n:ℝ)*stretched τ n) := by
  intro k
  have hp := Within.of_poly (le_scale ξ) (show PolynomiallyBounded (fun n : ℕ => (n+1)^k) from
    ⟨⟨1,k⟩,fun n => by simp [Monomial.eval]⟩)
  obtain ⟨p,hp⟩ := hB.mul hp
  obtain ⟨m,hm⟩ := eventually_atTop.mp (local_fit p hξ hlt)
  refine ⟨m,fun n hn => ?_⟩
  have hc := (hp n).trans (hm n hn)
  have h : ((B n:ℝ)*((n:ℝ)+1)^k) ≤ (2:ℝ)^((n:ℝ)^τ) := by
    have h' := (Nat.le_floor_iff (by positivity : 0 ≤ (2:ℝ)^((n:ℝ)^τ))).mp hc
    exact_mod_cast h'
  change |(B n:ℝ)*(1/(2:ℝ)^((n:ℝ)^τ))| ≤ 1/((n:ℝ)+1)^k
  rw [abs_of_nonneg (by positivity),mul_one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using h)

private theorem scale_inverse (B c n : ℕ) (hB : 0 < B) (hc : 0 < c) :
    (B:ℝ)*(inverseThreshold (c*B) 0 n : ℝ) = inverseThreshold c 0 n := by
  unfold inverseThreshold
  push_cast
  simp only [pow_zero,mul_one]
  field_simp

theorem extraction_losses {ξ τI τO : ℝ} (hξ : 0 < ξ) (hI : ξ < τI) (hO : ξ < τO)
    {B : ℕ → ℕ} (pos : ∀ n, 0 < B n) (hB : Within (scale ξ) B)
    (L K R P : ℕ → ℕ) (hL : PolynomiallyBounded L) (hK : PolynomiallyBounded K)
    (hR : PolynomiallyBounded R) (hP : PolynomiallyBounded P) :
    ∀ᶠ n : ℕ in atTop, ∀ os orr gc src : ℝ,
      os ≤ stretched τO n → orr ≤ stretched τO n → gc ≤ stretched τI n → src ≤ stretched τI n →
      os < 1 ∧ KE.endpointLoss (L n) (K n) (R n) os orr gc ≤
        (orientedThreshold (inverseThreshold (2*B n) 0 n) (P n) : ℝ)/16 ∧
      (L n:ℝ)*orr + src ≤ (inverseThreshold (B n) 0 n : ℝ)/4 := by
  let o := fun n => (B n:ℝ)*stretched τO n
  let i := fun n => (B n:ℝ)*stretched τI n
  have ho : Negligible o := negligible_weighted hξ hO hB
  have hi : Negligible i := negligible_weighted hξ hI hB
  obtain ⟨m,hm⟩ := AsymptoticBudgets.eventual_original_budgets L K R P hL hK hR hP
    o o o o i i ho ho ho ho hi hi 2 0 1 0 (by decide) (by decide)
  filter_upwards [eventually_ge_atTop m] with n hn
  intro os orr gc src hs hr hg ht
  obtain ⟨one,ep,mg⟩ := hm n hn
  have bp : (0:ℝ) < B n := by exact_mod_cast pos n
  have hb1 : (1:ℝ) ≤ B n := by exact_mod_cast pos n
  have heq : (B n:ℝ)*((orientedThreshold (inverseThreshold (2*B n) 0 n) (P n):ℝ)/16) =
      (orientedThreshold (inverseThreshold 2 0 n) (P n):ℝ)/16 := by
    unfold orientedThreshold
    push_cast
    rw [← scale_inverse (B n) 2 n (pos n) (by decide)]
    ring
  have meq : (B n:ℝ)*((inverseThreshold (B n) 0 n:ℝ)/4) =
      (inverseThreshold 1 0 n:ℝ)/4 := by
    have h := scale_inverse (B n) 1 n (pos n) (by decide)
    rw [one_mul] at h
    rw [← h]; ring
  refine ⟨(hs.trans (le_mul_of_one_le_left (by unfold stretched; positivity) hb1)).trans_lt one, ?_, ?_⟩
  · apply (le_of_mul_le_mul_left _ bp)
    rw [heq]
    apply le_trans _ ep
    unfold KE.endpointLoss
    dsimp only [o,i]
    have w1 : 0 ≤ (L n:ℝ)*(KE.labelBits (R n):ℝ) := by positivity
    have w2 : 0 ≤ ((L n+K n:ℕ):ℝ) := by positivity
    calc
      _ ≤ (B n:ℝ)*((L n:ℝ)*(KE.labelBits (R n):ℝ)*stretched τO n+
        ((L n+K n:ℕ):ℝ)*stretched τO n+stretched τI n) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs w1)
          (mul_le_mul_of_nonneg_left hr w2)) hg) bp.le
      _ = _ := by ring
  · apply (le_of_mul_le_mul_left _ bp)
    rw [meq]
    apply le_trans _ mg
    dsimp only [o,i]
    calc
      _ ≤ (B n:ℝ)*((L n:ℝ)*stretched τO n+stretched τI n) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) ht) bp.le
      _ = _ := by ring

end NuSeal.NativeWork
