import Solution
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! ## Small graphs and the zero-dimensional boundary -/

namespace DimensionAudit
open PackingToRank Module

private abbrev pairGraph := (⊥ : SimpleGraph (Fin 2))

private theorem pair_rank (m : ℕ) : packingRank pairGraph m = 2*m := by
  refine le_antisymm (by simpa using packingRank_le pairGraph m) ?_
  rw [le_packingRank_iff]
  exact ⟨fun _ => ⊤, fun _ _ h => False.elim h, by simp⟩

private theorem pair_endpoint : packingNumber pairGraph = 2 := by
  apply le_antisymm
  · simpa using packingNumber_le_card pairGraph
  · simpa [pair_rank] using packingRatio_le pairGraph Nat.one_pos

-- Transferring two isolated vertices gives a five-cycle.
example (r : ℕ) (hr : 0 < r) :
    rankDimension (transfer pairGraph) r = 2*r + (r+1)/2 := by
  rw [rankDimension_transfer pairGraph hr, Fintype.card_fin]
  have hu := (packingBudget_spec pairGraph hr).2
  rw [pair_rank] at hu
  have hl : packingBudget pairGraph r ≤ (r+1)/2 :=
    Nat.sInf_le (s := {m | 0 < m ∧ r ≤ packingRank pairGraph m})
      ⟨by omega, by rw [pair_rank]; omega⟩
  omega

example : xiF (transfer pairGraph) = 5/2 := by
  rw [xiF_transfer, pair_endpoint, Fintype.card_fin]
  norm_num

example : Attained (transfer pairGraph) := by
  rw [attained_transfer_iff]
  exact ⟨1,Nat.one_pos,by norm_num [pair_rank, pair_endpoint]⟩

-- Adding the one edge changes the feasibility threshold from ⌈r/2⌉ to r.
example (m r : ℕ) :
    HasRepresentation (transfer (⊤ : SimpleGraph (Fin 2))) (2*r + m) r ↔ r ≤ m := by
  simpa only [Fintype.card_fin, packingRank_complete] using
    (transfer_iff_packing (G := (⊤ : SimpleGraph (Fin 2))) (m := m) (r := r))

example : HasRepresentation (transfer pairGraph) 0 0 :=
  (transfer_iff_packing (m := 0) (r := 0)).mpr (Nat.zero_le _)

example : ¬ HasRepresentation (transfer pairGraph) 2 1 := by
  intro h
  have hd := transfer_dim_lower Nat.one_pos h
  norm_num at hd

-- A line at x can be tilted, so intersections alone need not recover a packing.
open Submodule in
example :
    ∃ B X C : Submodule ℂ (Space 2), finrank ℂ B = 1 ∧ finrank ℂ X = 1 ∧
      finrank ℂ C = 1 ∧ X ⟂ C ∧ X ⊓ Bᗮ = ⊥ := by
  let b : Space 2 := WithLp.toLp 2 ![1,0]
  let x : Space 2 := WithLp.toLp 2 ![1,1]
  let c : Space 2 := WithLp.toLp 2 ![1,-1]
  have nz (v : Space 2) (h : v 0 = 1) : v ≠ 0 := by
    intro hv
    simp [hv] at h
  refine ⟨ℂ ∙ b, ℂ ∙ x, ℂ ∙ c, finrank_span_singleton (nz b rfl),
    finrank_span_singleton (nz x rfl), finrank_span_singleton (nz c rfl), ?_, ?_⟩
  · simp [isOrtho_span, x, c, PiLp.inner_apply, Fin.sum_univ_two]
  · refine eq_bot_iff.mpr fun v hv => ?_
    obtain ⟨hx,hb⟩ := mem_inf.mp hv
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
    rw [mem_orthogonal_singleton_iff_inner_right, inner_smul_right] at hb
    simp [b, x, PiLp.inner_apply, Fin.sum_univ_two] at hb
    simp [hb]

-- The first row of values in the ceiling table, including the jump at d = 7.
example :
    ⌈lambda * ((1:ℕ):ℝ)⌉₊ = 3 ∧ ⌈lambda * 2⌉₊ = 5 ∧ ⌈lambda * 3⌉₊ = 7 ∧
    ⌈lambda * 4⌉₊ = 9 ∧ ⌈lambda * 5⌉₊ = 11 ∧ ⌈lambda * 6⌉₊ = 13 ∧
    ⌈lambda * 7⌉₊ = 16 ∧ ⌈lambda * 8⌉₊ = 18 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hl : 7/5 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hu : Real.sqrt 2 < 71/50 := by nlinarith
  unfold lambda
  repeat' apply And.intro
  all_goals
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    constructor <;> linarith

end DimensionAudit

namespace DimensionAudit
open TreeRank

example : order 0 = 8 ∧ common 0 = 8936 ∧ budget 0 = 28988392 := by decide

example : common 1 = 26824 ∧ budget 1 = 87017080 := by decide

example : value < 3244 + 59 / 65961 := by norm_num [value]

example : Simultaneous.{0} Binary.graph := Binary.simultaneous

example : Proj ℝ Binary.graphᶜ 28988392 8936 := (Binary.simultaneous.{0}.real_model.minimum 0).1

example : Fit (ZMod 3) Binary.graph 28988392 8936 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ((Binary.simultaneous.{0}.fields (ZMod 3) (by rw [ZMod.ringChar_zmod_n]; decide)).minimum 0).1

example : value < haemers (ZMod 2) Binary.graph := by
  obtain ⟨h,k⟩ := Binary.char_two_gap (ZMod 2) (ZMod.ringChar_zmod_n 2)
  exact h.trans_le k

example : ∀ D, Fit ℚ Binary.graph D (common 1) → 87017080 ≤ D :=
  fun _ h => ((Binary.fit_sharp ℚ).minimum 1).2 h

end DimensionAudit

namespace DimensionAudit
open Fifteen PackingToRank

example : (squareList.act (4 : Fin 8) = none ∧ squareList.act (5 : Fin 8) = none) ∧
    squareList.dst (4 : Fin 8) ≠ squareList.dst (5 : Fin 8) := by decide

example : packingRank G 15 + 45 = 15 * Q seven B := by
  have h := exact_G 1
  have hceil : ⌈lambda * ((1:ℕ):ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by decide)]
    have hv := lambda_interval
    norm_num
    constructor <;> linarith [hv.1,hv.2]
  rw [hceil] at h
  simpa using h

example : packingRank C 15 + 15 = 15 * Q twist B := by simpa using exact_C Nat.one_pos

example : packingRank (graph seven 25690276) 0 = 0 := packingRank_zero _

example : ∀ d, packingRank (graph seven 25690276) (15*d) + 15*⌈lambda*d⌉₊ =
    15 * (Q seven 25690276 * d) := by
  intro d
  apply Fifteen.compile
  · rw [seven_weights]; decide
  · rw [seven_equivalence]; exact seven_minimum d

end DimensionAudit
