import Theoretical.Foundations.Retained.TrimCosts
import Theoretical.Foundations.GamePerfect.TracialLoss
import Theoretical.Foundations.GameCoding.GameTail

/-! # From the retained graph to the exact size-dependent estimate -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n b : ℕ} {z t ε : ℝ} {F : Coeff}
variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n}

theorem permitted_diagonal (hm : Measurement M)
    (ho : ∀ x a, a ∉ G.allowed x → M x a = 0) (ht : 0 < G.weight x x) :
    G.lossAt M x x = 0 := by
  rw [Arena.lossAt,diagonal_sum hm]
  suffices (∑ a, G.cost M x x a a) = 0 by rw [this,zero_div]
  apply sum_eq_zero
  intro a _
  rw [Arena.cost]
  split
  · rename_i hh
    have ha : a ∉ G.allowed x := fun hx => (G.allowed_iff _ _).mp hx ⟨ht,hh⟩
    simp [ho x a ha]
  · rfl

theorem retained_loss (h : Fits F G.graph.Adj z L) (hd : 0 < d) (hz : 0 ≤ z)
    (hs : (G.vertices.card:ℝ)*z ≤ 1/2) (hn : ∀ x, (G.allowed x).Nonempty)
    (ho : ∀ x a, a ∉ G.allowed x → answers L x a = 0)
    (hc : score L ≤ ((m+1:ℕ):ℝ)) :
    ∃ M : Strategy m n d, Measurement M ∧
      G.loss M ≤ ((m+1:ℕ):ℝ)-score L + 16*((G.vertices.card:ℝ)*z)^2 := by
  obtain ⟨N,hr,he,hN⟩ := repaired_survivors h hz hs ho
  obtain ⟨M,K,hf,hM⟩ := fill_survivors hr.row hn hN
  refine ⟨M,hf.output,G.average_le ?_⟩
  intro x y ht
  by_cases hxy : x = y
  · subst y
    rw [permitted_diagonal hf.output hM ht]
    exact add_nonneg (sub_nonneg.mpr hc) (by positivity)
  have h₁ := hr.two_missing (h.proj none) hxy
  have h₂ := surviving_total h hr he hN hxy ht
  rw [Arena.lossAt,score,div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  refine (hf.pair_le hr.row G x y).trans ?_
  rw [add_assoc,add_comm,add_mul,sub_mul,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  exact add_le_add h₁ h₂

theorem Arena.vertex_window (ht : G.sound ε) (hz : 0 ≤ z)
    (hs : (G.vertices.card:ℝ)*z < 1) (hn : ∀ x, (G.allowed x).Nonempty) :
    envelope F G.trimmed.Adj z ≤ (m:ℝ)-ε + 16*((G.vertices.card:ℝ)*z)^2 := by
  refine envelope_le hz fun d hd U h => ?_
  have hc := Arena.window_cap h hd hz hs hn
  by_cases hh : (G.vertices.card:ℝ)*z ≤ 1/2
  · have he := Arena.pad_score U hd
    have h₀ : score (anchored (G.padZeros U)) ≤ ((m+1:ℕ):ℝ) := by
      rw [he,Nat.cast_add,Nat.cast_one]
      linarith
    obtain ⟨M,hm,hl⟩ := retained_loss (Arena.pad_fits h hz) hd hz hh hn
      (Arena.removed_zero U) h₀
    rw [he,Nat.cast_add,Nat.cast_one] at hl
    linarith [ht d hd M hm]
  · obtain ⟨k,hk,M,hm,_,hl⟩ := Effective.plays_one G
    have h₁ := (ht k hk M hm).trans hl
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (le_of_not_ge hh) 2
    linarith

end BoundaryDomains.Saturation
