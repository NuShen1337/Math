import Paper.Bounds.Profiles.CloneOptimum

/-! # The price of imposing the largest possible score -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

variable [NeZero k]

theorem top_price_copies (he : ∀ v, ¬E v v) :
    topPrice (copiesOf E k) = (k:ℝ)^2 * topPrice E := by
  have h₁ := (minimum_face E).1
  have h₂ := (minimum_face (copiesOf E k)).1
  apply le_antisymm
  · apply h₂.2
    change (soft .complex (copiesOf E k),(k:ℝ)^2*topPrice E) ∈ region _
    rw [copies_soft]
    exact duplicate_limit k h₁.1
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos _)
  have h := shrink_limit he h₂.1
  rw [copies_soft,mul_div_cancel_left₀ _ hp.ne'] at h
  rw [mul_comm,← le_div_iff₀ (pow_pos hp 2)]
  exact h₁.2 h

theorem top_face_minimum (E : V → V → Prop) :
    IsLeast ((fun x => soft .complex E - x.1 + x.2) ''
      {x ∈ region E | x.1 = soft .complex E}) (topPrice E) := by
  have h := (minimum_face E).1
  refine ⟨⟨(soft .complex E,topPrice E),⟨h.1,rfl⟩,by simp⟩,?_⟩
  rintro _ ⟨⟨a,b⟩,⟨hx,rfl⟩,rfl⟩
  simp only [sub_self,zero_add]
  exact h.2 hx

theorem clone_law (he : ∀ v, ¬E v v) :
    topPrice (copiesOf E k) = (k:ℝ)^2 * topPrice E ∧ gap E ≤ topPrice E ∧
    (0 < gap E → 1 < k → gap (copiesOf E k) < topPrice (copiesOf E k)) := by
  have h := (minimum_face E).2
  refine ⟨top_price_copies he,h,?_⟩
  intro hg hk
  rw [copies_gap,top_price_copies he]
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  exact (mul_lt_mul_of_pos_right (show (k:ℝ) < (k:ℝ)^2 by nlinarith) hg).trans_le
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))

theorem loss_remainder (he : ∀ v, ¬E v v) {x : ℝ × ℝ}
    (hx : x ∈ region (copiesOf E k)) :
    gap (copiesOf E k) + (1-1/(k:ℝ))*x.2 ≤ soft .complex (copiesOf E k) - x.1 + x.2 := by
  rw [region_copies he] at hx
  obtain ⟨⟨s,b⟩,hb,rfl⟩ := hx
  have hi := (region_le hb).2
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos _)
  rw [copies_gap,copies_soft,gap]
  change s-b ≤ strict .complex E at hi
  change (k:ℝ)*_ + (1-1/(k:ℝ))*((k:ℝ)^2*b) ≤
    (k:ℝ)*soft .complex E - (k:ℝ)*s + (k:ℝ)^2*b
  have hh : (1-1/(k:ℝ))*((k:ℝ)^2*b) = (k:ℝ)^2*b - (k:ℝ)*b := by field_simp
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left hi hk.le]

theorem unique_minimum (he : ∀ v, ¬E v v) (hk : 1 < k) {x : ℝ × ℝ}
    (hx : x ∈ region (copiesOf E k)) :
    soft .complex (copiesOf E k) - x.1 + x.2 = gap (copiesOf E k) ↔
    x = ((k:ℝ) * strict .complex E,0) := by
  constructor
  · intro h
    have hr := loss_remainder he hx
    have hk' : (1:ℝ) < k := by exact_mod_cast hk
    have hh : 0 < 1-1/(k:ℝ) := sub_pos.mpr
      ((div_lt_one (by linarith : (0:ℝ) < k)).mpr hk')
    have hz : x.2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith :
      (1-1/(k:ℝ))*x.2 ≤ 0) hh) (region_box hx).2.1
    rw [gap,strict,copies_envelope _ E le_rfl] at h
    exact Prod.ext (show x.1 = (k:ℝ)*strict .complex E by unfold strict; linarith) hz
  · rintro rfl
    unfold gap strict
    rw [copies_envelope _ E le_rfl]
    simp

end BoundaryDomains.Bounds.Loss
