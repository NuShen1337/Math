import Theoretical.Foundations.Retained.TrimRanks
import Theoretical.Foundations.GameLoss.PositiveLimit

/-! # The original clique count and the empty-row obstruction -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n b : ℕ} {z t ε : ℝ} {F : Coeff}
variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n}

theorem Arena.trimmed_le (G : Arena m n) :
    1 + soft F G.trimmed.Adj ≤ soft F G.graph.Adj := by
  apply le_soft
  intro z hz
  refine (add_le_add (le_refl _) (soft_le_envelope F G.trimmed.Adj hz)).trans ?_
  rw [add_comm,← le_sub_iff_add_le]
  refine envelope_le hz.le fun d hd U h => ?_
  have hu := (Arena.pad_fits h hz.le).le_envelope hd
  rw [Arena.pad_score U hd] at hu
  linarith

theorem Arena.trimmed_cap (G : Arena m n) :
    soft F G.trimmed.Adj ≤ (m:ℝ) := by
  have hh := (G.trimmed_le (F := F)).trans G.soft_le
  rw [Nat.cast_add,Nat.cast_one] at hh
  linarith

theorem Arena.trimmed_limited (ht : G.sound ε) :
    soft F G.trimmed.Adj ≤ (m:ℝ)-ε := by
  have hh := (G.trimmed_le (F := F)).trans (Arena.limiting ht)
  rw [Nat.cast_add,Nat.cast_one] at hh
  linarith

theorem Arena.trimmed_strict (hs : G.approaches) :
    strict .complex G.trimmed.Adj = (m:ℝ) := by
  obtain ⟨t,ht,hf⟩ := G.floor_weight
  refine le_antisymm ((strict_le_soft _ _).trans G.trimmed_cap) ?_
  by_contra! hh
  have hp := mul_pos ht (sub_pos.mpr hh)
  obtain ⟨d,hd,M,hM,hc,hl⟩ := hs _ (half_pos hp)
  linarith [Arena.trimmed_charge hM hc hd ht hf]

theorem Arena.nonempty_of_approach (hs : G.approaches) (x : Fin m) :
    (G.allowed x).Nonempty := by
  by_contra hx
  have hh : strict .complex G.trimmed.Adj ≤ (m:ℝ)-1 := by
    refine envelope_le le_rfl fun d hd U hu => ?_
    have hb (i) : (G.allowed i).card ≤ n := by simpa using (G.allowed i).card_le_univ
    obtain ⟨hp,he⟩ := Arena.vacancy_formula hu hd le_rfl hb (by simp) G.answers
    have h₀ : (fun a => G.padZeros U (x,a)) = (fun _ : Fin n => (0 : Square d)) :=
      funext fun a => Arena.removed_zero U x a (fun ha => hx ⟨a,ha⟩)
    have h₁ := single_le_sum (s := univ) (fun i _ => hp i) (mem_univ x)
    rw [he,h₀] at h₁
    simp only [totalRank,rank_zero,sum_const_zero,Nat.cast_zero,zero_div,sub_zero] at h₁
    linarith
  rw [Arena.trimmed_strict hs] at hh
  linarith

end BoundaryDomains.Saturation
