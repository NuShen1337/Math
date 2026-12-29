import Theoretical.Foundations.GameCoding.GameTail

/-! # An eighth of the previous loss and arbitrarily small approximation costs -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem tailStep.oracular (h : tailStep G) (k : ℕ) : oracularPlay G ((1/2:ℝ)^k) := by
  obtain ⟨L,hl⟩ := h
  suffices oracularPlay G ((1/2:ℝ)^k) ∧ ∀ i, oracularPlay (L.arena i) ((1/2:ℝ)^k) from this.1
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨oracularPlay.one G,fun i => oracularPlay.one (L.arena i)⟩
  | succ k ih =>
    have hp : 0 < (1/2:ℝ)^k := by positivity
    have hs : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨hG,hL⟩ := hl _ hp hs ih.1 ih.2 _ (half_pos hp)
    refine ⟨oracularPlay.mono hG ?_,fun i => oracularPlay.mono (hL i) ?_⟩ <;> rw [pow_succ] <;> linarith

theorem tailStep.dyadic (h : tailStep G) (k : ℕ) : plays G ((1/2:ℝ)^k) :=
  (h.oracular k).restrict

theorem tailStep.approaches (h : tailStep G) : G.approaches := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1/2:ℝ) < 1)
  exact plays_mono (h.dyadic k) hk.le

end BoundaryDomains.Effective
