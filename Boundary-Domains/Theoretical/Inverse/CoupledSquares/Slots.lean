import Statement.Inverse.CoupledSquares.JointAnswers

/-! # Every variable has one designated occurrence and no row repeats it -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

theorem occurs_left (q : Context r) : Occurs q .fst (left q) :=
  .inl ⟨rfl,rfl⟩

theorem occurs_right (q : Context r) : Occurs q .snd (right q) :=
  .inr (.inl ⟨rfl,rfl⟩)

theorem occurs_home (v : Label r) : Occurs (home v).1 (home v).2 v := by
  rcases v with ⟨i,⟨s,t⟩|k⟩
  · cases s <;> cases t <;> simp [Occurs,home,base,left,right,corner]
  · fin_cases k <;> simp [Occurs,home,base,left,right,third,aux]

theorem home_unique (h : Occurs q c v) (he : q = (home v).1) : c = (home v).2 := by
  subst q
  rcases v with ⟨i,⟨s,t⟩|k⟩
  · cases s <;> cases t <;> simp [Occurs,home,base,left,right,third,aux,corner] at h ⊢ <;> exact h
  · fin_cases k <;> simp [Occurs,home,base,left,right,third,aux,corner] at h ⊢ <;> first | exact h | exact h.symm

theorem same_test {a b : Answer} (hne : a ≠ b) : (graph r).Adj (q,a) (q,b) :=
  ⟨fun he => hne (congrArg Prod.snd he),.inl rfl⟩

theorem cross_test (h : Occurs q c v) (he : Occurs q' e v) (hne : q ≠ q')
    (s t u : Bool) : (graph r).Adj (q,position c s t) (q',position e (!s) u) :=
  ⟨fun hh => hne (congrArg Prod.fst hh),.inr ⟨v,c,e,s,t,u,h,he,rfl,rfl⟩⟩

end BoundaryDomains.Coupled
