import Theoretical.Foundations.Retained.RowSizes
import Theoretical.Foundations.GameLoss.TotalLoss

/-! # A rank-sensitive correction on the surviving support -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n b : ℕ} {z t ε : ℝ} {F : Coeff}
variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n}

theorem repair_kept {U : Table (Fin n) d} {s : Finset (Fin n)}
    (h : Controlled s U z) (ho : ∀ a ∉ s, U a = 0) (hz : 0 ≤ z)
    (hs : (s.card:ℝ)*z ≤ 1/2) :
    ∃ V : Table (Fin n) d, Clique V ∧ (∀ a, (V a).rank = (U a).rank) ∧
      (∀ a, energy (V a-U a) ≤ 8*s.card*z^2*(V a).rank) ∧ ∀ a ∉ s, V a = 0 := by
  obtain ⟨W,hw⟩ := h.repair hz hs
  let V : Table (Fin n) d := fun a => if a ∈ s then W a else 0
  have h₁ (a) (ha : a ∈ s) : V a = W a := ite_eq_left ha
  have h₀ (a) (ha : a ∉ s) : V a = 0 := ite_eq_right ha
  refine ⟨V,⟨?_,?_⟩,?_,?_,h₀⟩
  · intro a
    by_cases ha : a ∈ s
    · rw [h₁ a ha]
      exact hw.proj _ ha
    · rw [h₀ a ha]
      exact projection_zero _
  · intro a c hac
    by_cases ha : a ∈ s
    · by_cases hc : c ∈ s
      · rw [h₁ a ha,h₁ c hc,hw.orth a ha c hc hac]
      · rw [h₀ c hc,Matrix.mul_zero]
    · rw [h₀ a ha,Matrix.zero_mul]
  · intro a
    by_cases ha : a ∈ s
    · rw [h₁ a ha,hw.ranks _ ha]
    · rw [h₀ a ha,ho a ha]
  · intro a
    by_cases ha : a ∈ s
    · rw [h₁ a ha]
      exact (repaired_energy (h.proj a ha) (hw.proj a ha) (hw.ranks a ha)
        (hw.error a ha)).trans_eq (by ring)
    · simp [h₀ a ha,ho a ha,energy,pair]

theorem repaired_survivors (h : Fits F G.graph.Adj z L) (hz : 0 ≤ z)
    (hs : (G.vertices.card:ℝ)*z ≤ 1/2)
    (ho : ∀ x a, a ∉ G.allowed x → answers L x a = 0) :
    ∃ N : Strategy m n d, Patched L N z ∧
      (∀ x, (∑ a, energy (N x a-answers L x a)) ≤ 8*(G.allowed x).card*z^2*d) ∧
      ∀ x a, a ∉ G.allowed x → N x a = 0 := by
  have hm (x) : Controlled (G.allowed x) (answers L x) z :=
    ⟨fun a _ => (row_fits h x).proj a,fun a _ c _ => (row_fits h x).edge a c⟩
  have hb (x) : ((G.allowed x).card:ℝ)*z ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast G.row_size x) hz).trans hs
  choose N hn hr he hzero using fun x => repair_kept (hm x) (ho x) hz (hb x)
  have hp : Patched L N z := by
    refine ⟨hn,hr,fun x a => (he x a).trans ?_⟩
    have hv : (G.allowed x).card ≤ n := by simpa using (G.allowed x).card_le_univ
    gcongr
  refine ⟨N,hp,?_,hzero⟩
  intro x
  refine (sum_le_sum (s := univ) fun a _ => he x a).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp.row_bound x) (by positivity)

end BoundaryDomains.Saturation
