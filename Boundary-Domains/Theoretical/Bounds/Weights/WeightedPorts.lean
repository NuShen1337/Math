import Statement.Bounds.Sparse.Graph
import Theoretical.Bounds.Weights.Weighted

/-! # A weighted obstruction from matched copies of the actual ports -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {K : Type} [RCLike K] {k m r : ℕ} {B : Block ℝ k k} {d τ η : ℝ}
  {w : Fin k → Fin k → ℕ}

theorem weight_trace (hk : 0 < k) (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) :
    d ≤ B.trace := by
  have hi (i : Fin k) : d ≤ (k:ℝ)*B i i := by
    simpa [ite_mul,mul_ite] using weight_scalar hk hb hd (fun j => if j = i then 1 else 0)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at h
  exact le_of_mul_le_mul_left h (by positivity : 0 < (k:ℝ))

theorem copy_count (hd : ∀ i, ∑ j, B i j = d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) :
    ∑ i, ((copies w i).card:ℝ) = (k:ℝ)*d - B.trace := by
  simp [copies,Finset.card_sigma,hw,Finset.sum_sub_distrib,hd,Matrix.trace]

theorem copy_sum (w : Fin k → Fin k → ℕ) (i : Fin k) (f : CopyIndex k → ℝ) :
    ∑ a ∈ copies w i, f a = ∑ j, ∑ l ∈ Finset.range (w i j), f ⟨j,l⟩ := by
  rw [copies,Finset.sum_sigma]

/-- On an empty outer row any one projection may serve as the representative. -/
theorem row_representative (i : Fin k) (P : CopyIndex k → Block K m m)
    (A : Block K m m) (h : 2 * ∑ a ∈ copies w i, energy (P a-A) ≤
      ((copies w i).card:ℝ)*r*τ) :
    ∃ t : CopyIndex k, ∑ a ∈ copies w i, energy (P t-P a) ≤ ((copies w i).card:ℝ)*r*τ := by
  rcases (copies w i).eq_empty_or_nonempty with hz|hne
  · exact ⟨⟨i,0⟩,by simp [hz]⟩
  obtain ⟨t,_,ht⟩ := representative _ hne P A
  exact ⟨t,ht.trans h⟩

/-- The diagonal is charged once. Every off-diagonal weight is the number
of pairs of actual matched copies, with both orientations counted. -/
theorem weighted_ports (hk : 0 < k) (hr : 0 < r)
    (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (P : Fin k → CopyIndex k → Block K m m) (A : Fin k → Block K m m)
    (hp : ∀ i a, IsProjection (P i a) ∧ (P i a).rank = r)
    (hv : ∀ i, 2 * ∑ a ∈ copies w i, energy (P i a-A i) ≤ ((copies w i).card:ℝ)*r*τ)
    (he : ∀ i j l, l < w i j → pair (P i ⟨j,l⟩) (P j ⟨i,l⟩) ≤ (r:ℝ)*η) :
    (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d - B.trace)*(6*τ+3*η)) ≤ m := by
  choose t ht using fun i => row_representative i (P i) (A i) (hv i)
  let Q := fun i => P i (t i)
  have hQ (i) : IsProjection (Q i) := (hp i (t i)).1
  have hR (i) : (Q i).rank = r := (hp i (t i)).2
  have hcount := copy_count hd hw
  have hL : 0 ≤ (k:ℝ)*d - B.trace := by
    rw [← hcount]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hT : 0 < B.trace := hd'.trans_le (weight_trace hk hb hd)
  refine weighted_moment hk hr hb hd Q hQ hR
    (add_pos_of_pos_of_nonneg hT (mul_nonneg hL (by positivity))) hd'.le ?_
  let err := fun i j => ∑ l ∈ Finset.range (w i j), energy (Q i-P i ⟨j,l⟩)
  have hsum : ∑ i, ∑ j, err i j ≤ ((k:ℝ)*d - B.trace)*r*τ := by
    rw [← hcount,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hx := ht i
    rw [copy_sum] at hx
    exact hx
  have hsym (i j) : w i j = w j i := by
    by_cases hij : i = j
    · rw [hij]
    have hi := hb.isHermitian.apply i j
    apply Nat.cast_injective (R := ℝ)
    simpa [hw,hij,Ne.symm hij] using hi.symm
  have hrow (i j) : B i j * pair (Q i) (Q j) ≤
      (if i = j then B i i * (r:ℝ) else 0) +
      3*(err i j + err j i + (w i j:ℝ)*(r*η)) := by
    have h₁ (l) (hl : l ∈ Finset.range (w i j)) :
        pair (Q i) (Q j) ≤ 3*(energy (Q i-P i ⟨j,l⟩) + energy (Q j-P j ⟨i,l⟩) + (r:ℝ)*η) :=
      (port_overlap (hQ i) (hQ j) (hp _ _).1 (hp _ _).1).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (he i j l (Finset.mem_range.mp hl)))
          (by norm_num))
    have h₂ := Finset.sum_le_sum h₁
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.sum_const,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul] at h₂
    have h₃ : (w i j:ℝ)*pair (Q i) (Q j) ≤ 3*(err i j + err j i + (w i j:ℝ)*(r*η)) := by
      unfold err
      rw [hsym j i]
      exact h₂
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,← energy,projection_energy (hQ i),hR]
      rw [hw,ite_eq_left rfl,sub_self,zero_mul] at h₃
      rw [hw,ite_eq_left rfl,sub_self]
      exact le_add_of_nonneg_right h₃
    · rw [ite_eq_right hij,zero_add]
      simpa only [hw,ite_eq_right hij,sub_zero] using h₃
  have hwc : ∑ i, ∑ j, (w i j:ℝ) = (k:ℝ)*d-B.trace := by
    simpa [copies,Finset.card_sigma] using hcount
  have hsum' : ∑ i, ∑ j, err j i ≤ ((k:ℝ)*d - B.trace)*r*τ := by
    rw [Finset.sum_comm]
    exact hsum
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hrow i j).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,hwc]
  change B.trace*r + _ ≤ _
  linarith

/-- A cluster may have any number of ports. When the number is zero,
values at unused indices can repeat the projection of the isolated vertex. -/
theorem weighted_certificate (hk : 0 < k) (hr : 0 < r)
    (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    {C D κ : ℝ} (hc : 0 ≤ C) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (T : Fin k → Finset (CopyIndex k × CopyIndex k))
    (ht : ∀ i, Poincare (copies w i) (T i) C)
    (hsize : ∀ i, 2*((T i).card:ℝ) ≤ ((copies w i).card:ℝ)*D)
    (P : Fin k → CopyIndex k → Block K m m)
    (hp : ∀ i a, IsProjection (P i a) ∧ (P i a).rank = r)
    (hi : ∀ i e, e ∈ T i → energy (P i e.1-P i e.2) ≤ (r:ℝ)*κ)
    (he : ∀ i j l, l < w i j → pair (P i ⟨j,l⟩) (P j ⟨i,l⟩) ≤ (r:ℝ)*η) :
    (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d - B.trace)*(6*(C*D*κ)+3*η)) ≤ m := by
  refine weighted_ports hk hr hb hd hd' hw (by positivity) hη P
    (fun i => center (copies w i) (P i)) hp ?_ he
  intro i
  have hs : ∑ e ∈ T i, energy (P i e.1-P i e.2) ≤ ((T i).card:ℝ)*(r*κ) := by
    simpa using Finset.sum_le_sum (hi i)
  have h₁ := ((ht i).matrix (P i)).trans (mul_le_mul_of_nonneg_left hs hc)
  linarith [mul_le_mul_of_nonneg_right (hsize i) (show 0 ≤ C*r*κ by positivity)]

end BoundaryDomains.Bounds
