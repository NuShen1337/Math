import Paper.Bounds.PortCounting.MatchingFibres

/-! # Counting both orientations of a matching edge -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Classical

variable {k : ℕ} {B : Block ℝ k k} {d : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}
  {G : Test (↥(labels w)) 2 21}

theorem twice_matching (h₀ : ∀ i, w i i = 0) (hs : ∀ i j, w i j = w j i)
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val) :
    2*(matchingEdges G).card = ∑ i, (copies w i).card := by
  let f := fun i j => if i < j then w i j else 0
  have he (i j : Fin k) : f i j + f j i = w i j := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.not_gt]
    · subst j; simp [f,h₀]
    · simp [f,h,h.not_gt,hs j i]
  rw [two_mul,matching_sum hs hG hf]
  change (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j) = _
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  simp [he,copies,card_sigma]

theorem matching_count (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val) :
    ((matchingEdges G).card:ℝ) = ((k:ℝ)*d-B.trace)/2 := by
  obtain ⟨h₀,hs⟩ := symm_weights hb hw
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm,← copy_count hd hw]
  exact_mod_cast twice_matching h₀ hs hG hf

theorem copy_row (hd : ∀ i, ∑ j, B i j = d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) (i : Fin k) :
    ((copies w i).card:ℝ) = d - B i i := by
  simp [copies,card_sigma,hw,sum_sub_distrib,hd]

theorem label_total (hd : ∀ i, ∑ j, B i j = d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) :
    (Fintype.card ↥(labels w):ℝ) = ∑ i, max 1 (d-B i i) := by
  rw [Fintype.card_coe,label_count,Nat.cast_sum]
  simp_rw [Nat.cast_max,Nat.cast_one,copy_row hd hw]

end BoundaryDomains.Bounds.Weighted
