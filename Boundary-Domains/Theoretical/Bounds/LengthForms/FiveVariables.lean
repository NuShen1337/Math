import Statement.Bounds.GramTree.GramTreeData

/-! # Representation of a prescribed positive rational by a positive quaternary form -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem scaled_coefficient {q : ℚ} {D : ℕ} (hq : 0 < q) (hD : 0 < D) (hd : q.den ∣ D) :
    ∃ z : ℤ, 0 < z ∧ (z:ℚ) = D * q := by
  obtain ⟨m,hm⟩ := hd
  have he : ((q.num * (m:ℤ) : ℤ):ℚ) = D*q := by
    rw [hm,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    have hp := q.den_pos
    conv_rhs => rhs; rw [← Rat.num_div_den q]
    field_simp
  refine ⟨_,?_,he⟩
  have hpos : (0:ℚ) < ((q.num * (m:ℤ) : ℤ):ℚ) := by rw [he]; positivity
  exact_mod_cast hpos

theorem MeyerDiagonal.rational (meyer : MeyerDiagonal) {a b c d e : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ u v w x y : ℚ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) ∧
      a*u^2 + b*v^2 + c*w^2 + d*x^2 = e*y^2 := by
  let D := a.den * b.den * c.den * d.den * e.den
  have hD : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
      d.den_pos) e.den_pos
  obtain ⟨A,hA,rA⟩ := scaled_coefficient ha hD ⟨b.den*c.den*d.den*e.den,by unfold D; ring⟩
  obtain ⟨B,hB,rB⟩ := scaled_coefficient hb hD ⟨a.den*c.den*d.den*e.den,by unfold D; ring⟩
  obtain ⟨C,hC,rC⟩ := scaled_coefficient hc hD ⟨a.den*b.den*d.den*e.den,by unfold D; ring⟩
  obtain ⟨E,hE,rE⟩ := scaled_coefficient hd hD ⟨a.den*b.den*c.den*e.den,by unfold D; ring⟩
  obtain ⟨F,hF,rF⟩ := scaled_coefficient he hD ⟨a.den*b.den*c.den*d.den,by unfold D; ring⟩
  obtain ⟨u,v,w,x,y,hn,h⟩ := meyer A B C E F hA hB hC hE hF
  refine ⟨u,v,w,x,y,by exact_mod_cast hn,?_⟩
  have hq := congrArg (fun z : ℤ => (z:ℚ)) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,rA,rB,rC,rE,rF] at hq
  apply mul_left_cancel₀ (show (D:ℚ) ≠ 0 by positivity)
  linear_combination hq

theorem represent_four (meyer : MeyerDiagonal) {b₁ b₂ b₃ b₄ : ℚ}
    (h₁ : 0 < b₁) (h₂ : 0 < b₂) (h₃ : 0 < b₃) (h₄ : 0 < b₄) (ha : 0 < a) :
    ∃ u v w t : ℚ, b₁*u^2 + (b₂*v^2 + (b₃*w^2 + b₄*t^2)) = a := by
  obtain ⟨u,v,w,t,s,hn,he⟩ := meyer.rational h₁ h₂ h₃ h₄ ha
  have hs : s ≠ 0 := by
    intro e
    simp [e] at he
    have ha' := mul_nonneg h₁.le (sq_nonneg u)
    have hb' := mul_nonneg h₂.le (sq_nonneg v)
    have hc' := mul_nonneg h₃.le (sq_nonneg w)
    have hd' := mul_nonneg h₄.le (sq_nonneg t)
    rcases hn with h|h|h|h|h
    · linarith [mul_pos h₁ (sq_pos_of_ne_zero h)]
    · linarith [mul_pos h₂ (sq_pos_of_ne_zero h)]
    · linarith [mul_pos h₃ (sq_pos_of_ne_zero h)]
    · linarith [mul_pos h₄ (sq_pos_of_ne_zero h)]
    exact h e
  refine ⟨u/s,v/s,w/s,t/s,?_⟩
  field_simp
  linarith

end BoundaryDomains.Bounds.Bag
