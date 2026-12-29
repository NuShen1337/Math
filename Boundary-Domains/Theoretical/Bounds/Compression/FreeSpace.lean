import Theoretical.Foundations.Tables.Repair
import Theoretical.Bounds.Compression.Energy

/-! # Common orthogonal complements and the endpoint of each radial interval -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Module
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {V : Type*} {m n : ℕ} {r : V → ℕ}

theorem free_space (Y : Frames K m r) (s : Finset V) :
    ∃ Q : Block K m m, IsProjection Q ∧ m ≤ Q.rank + ∑ v ∈ s, r v ∧
      ∀ v ∈ s, (Y v)ᴴ * Q = 0 := by
  classical
  let T := fun v => ((Y v)ᴴ).mulVecLin.ker
  have h : m ≤ finrank K ↥(s.inf T) + ∑ v ∈ s, r v := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty,finrank_top,Module.finrank_pi, Fintype.card_fin,
        Finset.sum_empty,add_zero]
    | @insert v s hv ih =>
      have he := Submodule.finrank_sup_add_finrank_inf_eq (T v) (s.inf T)
      have hu := (T v ⊔ s.inf T).finrank_le
      have hk := ((Y v)ᴴ).mulVecLin.finrank_range_add_finrank_ker
      have hr := ((Y v)ᴴ).rank_le_card_height
      rw [Fintype.card_fin] at hr
      rw [Finset.inf_insert, Finset.sum_insert hv]
      change _ + finrank K (T v) = _ at hk
      unfold Matrix.rank at hr
      omega
  obtain ⟨Q,hq,hr⟩ := projection_onto (s.inf T)
  refine ⟨Q,hq,by rwa [Matrix.rank,hr],?_⟩
  intro v hv
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec,zero_mulVec]
  have hmem : Q *ᵥ Pi.single i 1 ∈ s.inf T := by rw [← hr]; exact ⟨_,rfl⟩
  exact (Finset.inf_le (f := T) hv) hmem

theorem radialFloor_le_one {a b : ℕ} (ha : a < m) :
    radialFloor m a b ≤ 1 := by
  have h : min (a : ℝ) b < m := (min_le_left _ _).trans_lt (by exact_mod_cast ha)
  unfold radialFloor
  exact max_le zero_le_one (sub_le_self _ (div_nonneg (by positivity) (sub_nonneg.mpr h.le)))

theorem radialFloor_uniform {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hm : B < m) :
    1 - (B : ℝ)/(m-B : ℝ) ≤ radialFloor m a b := by
  have h₁ : max (a : ℝ) b ≤ B := max_le (by exact_mod_cast ha) (by exact_mod_cast hb)
  have h₂ : min (a : ℝ) b ≤ B := (min_le_max.trans h₁)
  have h₃ : (B : ℝ) < m := by exact_mod_cast hm
  apply le_max_of_le_right
  apply sub_le_sub_left
  exact (div_le_div_of_nonneg_right h₁ (by linarith : 0 ≤ (m:ℝ) - min (a:ℝ) b)).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))

private theorem beta_bounds {a b m k l t : ℝ} (ha : 0 ≤ a)
    (hm : max a b < m) (hk : m-a ≤ k) (hl : m-b ≤ l)
    (hp : 0 ≤ t) (hlow : k+l-m ≤ t) (hup : t ≤ min k l) :
    max 0 (1 - max a b / (m-min a b)) ≤ t/(Real.sqrt k * Real.sqrt l) ∧
    t/(Real.sqrt k * Real.sqrt l) ≤ 1 := by
  have hka : 0 < k := by linarith [le_max_left a b]
  have hlb : 0 < l := by linarith [le_max_right a b]
  have hu : 0 < max k l := lt_max_of_lt_left hka
  have hsub : 0 < m - min a b := sub_pos.mpr (min_le_max.trans_lt hm)
  have h₁ : m-min a b ≤ max k l := by
    rcases le_total a b with h|h
    · rw [min_eq_left h]; exact hk.trans (le_max_left _ _)
    · rw [min_eq_right h]; exact hl.trans (le_max_right _ _)
  have h₂ : max k l - max a b ≤ t := by
    rcases le_total k l with h|h
    · rw [max_eq_right h]; linarith [le_max_left a b]
    · rw [max_eq_left h]; linarith [le_max_right a b]
  have h₃ : min k l ≤ Real.sqrt k * Real.sqrt l := by
    rw [← Real.sqrt_mul hka.le]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) hka.le
  have h₄ : Real.sqrt k * Real.sqrt l ≤ max k l := by
    rw [← Real.sqrt_mul hka.le,Real.sqrt_le_iff]
    exact ⟨hu.le,by rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hlb.le hu.le⟩
  refine ⟨max_le (by positivity) ?_,(div_le_one (by positivity)).mpr (hup.trans h₃)⟩
  calc
    _ ≤ 1 - max a b / max k l := sub_le_sub_left
      (div_le_div_of_nonneg_left (by positivity) hsub h₁) _
    _ ≤ t / max k l := by rw [sub_div' hu.ne',one_mul,div_le_div_iff_of_pos_right hu]; exact h₂
    _ ≤ _ := div_le_div_of_nonneg_left hp (by positivity) h₄

theorem beta_mem {P Q : Block K m m} {a b : ℕ} (hp : IsProjection P) (hq : IsProjection Q)
    (ha : a < m) (hb : b < m) (hk : m ≤ P.rank + a) (hl : m ≤ Q.rank + b) :
    radialFloor m a b ≤ beta P Q ∧ beta P Q ≤ 1 := by
  exact beta_bounds (by positivity) (max_lt (by exact_mod_cast ha)
    (by exact_mod_cast hb)) (sub_le_iff_le_add.mpr (by exact_mod_cast hk))
    (sub_le_iff_le_add.mpr (by exact_mod_cast hl)) (overlap_nonneg hp hq)
    (overlap_lower hp hq) (le_min (overlap_le hp hq) (by rw [pair_comm]; exact overlap_le hq hp))

end BoundaryDomains.Bounds
