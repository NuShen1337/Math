import Theoretical.Inverse.Orders.RationalMix
import Paper.Inverse.Realization.SlopeUpper

/-! # Mixing a finite table with a near-maximizer at small operator error -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {i : Aggregation} {d n k l : ℕ}
  {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

theorem mix_total (E : V → V → Prop) (hd : 0 < d) (hn : 0 < n) (hk : 0 < k)
    (ht : t = (k:ℝ)/(k+l:ℝ)) (P : Table V d) (Q : Table V n) :
    expense .total E (mixture k l P Q) = t*expense .total E P + (1-t)*expense .total E Q := by
  simp only [expense,mixture_overlap hd hn hk ht,sum_add_distrib,mul_sum]

theorem mix_expense (i : Aggregation) (E : V → V → Prop)
    (hd : 0 < d) (hn : 0 < n) (hk : 0 < k)
    (ht : t = (k:ℝ)/(k+l:ℝ)) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : ∀ v, IsProjection (P v)) (hq : ∀ v, IsProjection (Q v)) :
    expense i E (mixture k l P Q) ≤ t*expense i E P + (1-t)*expense i E Q := by
  cases i with
  | total => exact (mix_total E hd hn hk ht P Q).le
  | worst =>
    have h₀ := sub_nonneg.mpr ht₁
    refine worst_le (add_nonneg (mul_nonneg ht₀ (nonnegative _ _ hp))
      (mul_nonneg h₀ (nonnegative _ _ hq))) ?_
    intro e he
    rw [mixture_overlap hd hn hk ht]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_worst he _) ht₀)
      (mul_le_mul_of_nonneg_left (le_worst he _) h₀)

theorem small_operator_window (hδ : 0 < δ) (ha : 0 < a) (hx : 0 < x) :
    ∃ z, 0 < z ∧ z ≤ δ ∧ a*z^2 ≤ x := by
  refine ⟨min δ (Real.sqrt (x/a)),lt_min hδ (by positivity),min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ ha]
  exact (Real.le_sqrt (by positivity) (by positivity)).mp (min_le_right _ _)

theorem mix_plateau (hδ : 0 < δ) (hE : (edges E).Nonempty)
    (he : ∀ z, 0 < z → z ≤ δ → envelope .complex E z = q)
    (hd : 0 < d) (hp : ∀ v, IsProjection (P v))
    (hk : 0 < k) (ht : t = (k:ℝ)/(k+l:ℝ)) (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (htx : t*expense i E P < x) :
    t*score P+(1-t)*q ≤ value i E x := by
  obtain ⟨z,hz,hz',hc⟩ := small_operator_window hδ (fee_pos hE i) (sub_pos.mpr htx)
  have h₁ := sub_pos.mpr ht₁
  rw [add_comm,← le_sub_iff_add_le,mul_comm (1-t),← le_div_iff₀ h₁,← he z hz hz']
  apply csSup_le (spectrum_nonempty _ _ hz.le)
  rintro _ ⟨n,hn,Q,hq,rfl⟩
  rw [le_div_iff₀ h₁,le_sub_iff_add_le,add_comm,mul_comm (score Q),← mixture_score hd hn hk ht hp hq.proj]
  refine le_csSup (readings_bdd _ _ _) ⟨_,mixture_dimension hd hn hk l,_,
    mixture_proj k l hp hq.proj,?_,rfl⟩
  refine (mix_expense i E hd hn hk ht ht₀ ht₁.le hp hq.proj).trans ?_
  rw [add_comm,← le_sub_iff_add_le]
  exact (mul_le_of_le_one_left (nonnegative i E hq.proj) (by linarith : 1-t ≤ 1)).trans
    ((operator_bound i hn hq).trans hc)

theorem secant (hδ : 0 < δ) (hE : (edges E).Nonempty)
    (he : ∀ z, 0 < z → z ≤ δ → envelope .complex E z = q)
    (hd : 0 < d) (hp : ∀ v, IsProjection (P v))
    (hs : q < score P) (hx : 0 < x) (hxe : x ≤ expense i E P) :
    q + (x/expense i E P)*(score P-q) ≤ value i E x := by
  have hp' := hx.trans_le hxe
  have hs' := sub_pos.mpr hs
  have hu := (div_le_one hp').mpr hxe
  by_contra! h
  have hl : max 0 ((value i E x-q)/(score P-q)) < x/expense i E P :=
    max_lt (div_pos hx hp') ((div_lt_iff₀ hs').mpr (by linarith))
  obtain ⟨k,l,hk,_,ht,ht'⟩ := rational_fraction (le_max_left _ _) hl hu
  have h₀ := (le_max_left _ _).trans_lt ht
  have hc := mix_plateau hδ hE he hd hp hk (l := l) rfl h₀.le (ht'.trans_le hu)
    ((lt_div_iff₀ hp').mp ht')
  have hm := (div_lt_iff₀ hs').mp ((le_max_right _ _).trans_lt ht)
  linarith

end BoundaryDomains.Plateau
