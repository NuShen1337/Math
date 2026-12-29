import Theoretical.Inverse.JointCosts.SmallWindows
import Theoretical.Foundations.Tables.Optimality

/-! # The least dyadic order meeting a score tolerance -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem choose_loss (ht : 0 < t) (h₁ : t ≤ 1) :
    ∃ n : ℕ, loss n ≤ t ∧ ((2:ℝ)^n) ≤ 2/t := by
  have he : ∃ n : ℕ, loss n ≤ t :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually (ge_mem_nhds ht)).exists
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases hn : Nat.find he with
  | zero => rw [pow_zero,one_le_div ht]; linarith
  | succ k =>
    have hl := lt_of_not_ge (Nat.find_min he (show k < Nat.find he by omega))
    rw [loss_eq,Nat.cast_pow,Nat.cast_ofNat,lt_div_iff₀ (by positivity)] at hl
    rw [pow_succ,le_div_iff₀ ht]
    linarith

theorem loss_later (n k : ℕ) : loss (n+k) ≤ loss n := by
  unfold loss
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem lower_target (h : Reaches F G.Adj z t d) (he : s ≤ t) : Reaches F G.Adj z s d := by
  obtain ⟨hd,P,hp,hs⟩ := h
  exact ⟨hd,P,hp,he.trans hs⟩

theorem strict_approx (h : NearStrict G) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Coeff, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, Reaches F G.Adj 0 (strict F G.Adj-ε) d ∧ (d:ℝ) ≤ C/ε := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨(i:ℝ)*2^N*2,by positivity,?_⟩
  intro F ε hε he'
  obtain ⟨n,hn,hl⟩ := choose_loss hε he'
  refine ⟨_,lower_target (hN (n+N) (by omega) F)
    (sub_le_sub_left ((loss_later n N).trans hn) _),?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  convert mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (i:ℝ)*2^N) using 1 <;> ring

end BoundaryDomains.Joint
