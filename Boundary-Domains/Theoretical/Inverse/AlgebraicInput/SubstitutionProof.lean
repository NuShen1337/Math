import Theoretical.Inverse.AlgebraicInput.RationalEvaluation

/-! # Polynomial division certified by finitely many rational evaluations -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Polynomial

variable {A : Data} {c : Test} {x y z : ℝ} {m k : ℕ}

theorem candidate_surjective (c : Test) : ∃ n, candidate n = c := by
  obtain ⟨m,k,l,h,q,r⟩ := c
  refine ⟨Encodable.encode ((m,k,l,h,q,r) : Payload),?_⟩
  rw [candidate,Encodable.encodek]

theorem divide_iff :
    (∀ i : Fin (samples A c), atRat c.q i.val * atRat c.r i.val =
      atRat A.p (((i.val:ℚ)+c.k)/c.m)) ↔
      poly c.q * poly c.r = substitute A c.m c.k := by
  constructor
  · intro he
    refine eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : Fin (samples A c) => (i.val:ℚ)) ?_ ?_ ?_
    · exact fun _ _ h => Fin.ext (Nat.cast_injective h)
    · intro i
      rw [eval_mul,eval_at,eval_at,eval_substitute]
      exact he i
    · rw [Fintype.card_fin,samples]
      have h := natDegree_mul_le (p := poly c.q) (q := poly c.r)
      have ha := degree_substitute A c.m c.k
      have hb := degree_le c.q
      have hd := degree_le c.r
      omega
  · intro he i
    rw [← eval_at,← eval_at,← eval_mul,he,eval_substitute]

theorem accepts_iff :
    accepts A c = true ↔ 0 < c.m ∧ (0:ℝ) < c.l ∧ (c.l:ℝ) < c.h ∧ (c.h:ℝ) < 3 ∧
    (c.m:ℝ)*A.lo-c.k < c.l ∧ (c.h:ℝ) < (c.m:ℝ)*A.hi-c.k ∧
    aeval (c.l:ℝ) (poly c.q) < 0 ∧ 0 < aeval (c.h:ℝ) (poly c.q) ∧
    ((2:ℝ) ≤ c.l ∨ ((c.l:ℝ) ≤ 2 ∧ (2:ℝ) ≤ c.h ∧ aeval (2:ℝ) (poly c.q) = 0)) ∧
    poly c.q * poly c.r = substitute A c.m c.k := by
  rw [accepts,decide_eq_true_eq,divide_iff,← cast_at,← cast_at,
    show aeval (2:ℝ) (poly c.q) = (atRat c.q 2:ℝ) by rw [cast_at]; norm_num]
  norm_cast

theorem shifted_root (hx : Defines A x) (hm : 0 < m) (k : ℕ) :
    aeval (m*x-k) (substitute A m k) = 0 := by
  rw [aeval_substitute,sub_add_cancel,mul_div_cancel_left₀ _ (by positivity)]
  exact hx.root

theorem shifted_unique (hx : Defines A x) (hm : 0 < m)
    (hl : (m:ℝ)*A.lo-k < y) (hr : y < (m:ℝ)*A.hi-k)
    (hy : aeval y (substitute A m k) = 0) : y = m*x-k := by
  rw [aeval_substitute] at hy
  have hm' : (0:ℝ) < m := by positivity
  have he := hx.unique _ ((le_div_iff₀ hm').mpr (by nlinarith))
    ((div_le_iff₀ hm').mpr (by nlinarith)) hy
  linarith [(div_eq_iff hm'.ne').mp he]

theorem divisor_unique (hx : Defines A x) (hc : accepts A c = true)
    (hl : (c.l:ℝ) ≤ y) (hr : y ≤ c.h) (hy : aeval y (poly c.q) = 0) :
    y = c.m*x-c.k := by
  obtain ⟨hm,_,_,_,h₁,h₂,_,_,_,he⟩ := accepts_iff.mp hc
  apply shifted_unique hx hm (h₁.trans_le hl) (hr.trans_lt h₂)
  rw [← he,map_mul,hy,zero_mul]

end BoundaryDomains.Isolator
