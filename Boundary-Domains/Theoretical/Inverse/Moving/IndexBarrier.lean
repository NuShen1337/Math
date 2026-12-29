import Theoretical.Inverse.Moving.DifferenceLimit

/-! # A minimum principle for one ordered eigenvalue, with no simplicity assumption -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem index_barrier (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin d)
    {C : ℝ} (hy : values (line_hermitian ha hb 0) i = y)
    (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, values (line_hermitian ha hb t) i < y-C*t →
      ∀ P : Square d, IsProjection P → ‖P‖ = 1 →
        line A B t * P = values (line_hermitian ha hb t) i • P → ‖P*B*P‖ ≤ C) :
    y-C ≤ values (line_hermitian ha hb 1) i := by
  by_contra! hn
  let f := fun t => values (line_hermitian ha hb t) i
  obtain ⟨K,hk,hu⟩ := exists_between (show C < y-f 1 by unfold f; linarith)
  let g := fun t => f t + K*t
  have hg : Continuous g := (value_continuous ha hb i).add (continuous_const.mul continuous_id)
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr
    (zero_le_one : (0:ℝ) ≤ 1)) hg.continuousOn
  have he : f t + K*t < y := (hmin (Set.right_mem_Icc.mpr zero_le_one)).trans_lt
    (show g 1 < y by unfold g; linarith)
  have ht' : 0 < t := by
    refine ht.1.lt_of_ne fun hz => ?_
    rw [← hz] at he
    change f 0 = y at hy
    linarith
  obtain ⟨P,hP,h₁,h₂,h₃⟩ := limit_projection ha hb i ht'
    (fun s h₀ hs => hmin ⟨h₀,hs.le.trans ht.2⟩)
  exact hk.not_ge (h₃.trans (h t ⟨ht',ht.2⟩ (show f t < _ by
    linarith [mul_lt_mul_of_pos_right hk ht']) P hP h₁ h₂))

theorem same_eigenvalue (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin d) (h : A=B) :
    values ha i = values hb i := by subst B; rfl

end BoundaryDomains.Clock.Curve
