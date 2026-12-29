import Theoretical.Bounds.Panel.RearPair

/-! # Two disjoint isometries inside a sufficiently large field basis -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem pick_columns {D : Block ℂ d n} (hd : Dᴴ * D = 1)
    (f g : Fin s → Fin n) (i j : Fin s) :
    ((D.submatrix id f)ᴴ * D.submatrix id g) i j =
      if f i = g j then 1 else 0 := by
  simpa [Matrix.mul_apply,Matrix.one_apply] using
    congrArg (fun M : Square n => M (f i) (g j)) hd

theorem two_columns {D : Block ℂ d n} (hd : Dᴴ * D = 1)
    (hf : Entries F D) (hx : P*D = 0) (hy : Q*D = 0) (hn : 2*s ≤ n) :
    ∃ C B : Block ℂ d s, Cᴴ*C = 1 ∧ Bᴴ*B = 1 ∧ Cᴴ*B = 0 ∧ Entries F C ∧ Entries F B ∧
      P*C=0 ∧ P*B=0 ∧ Q*C=0 ∧ Q*B=0 := by
  let f : Fin s → Fin n := fun i => ⟨i,by omega⟩
  let g : Fin s → Fin n := fun i => ⟨s+i,by omega⟩
  have hi : Function.Injective f := fun i j e => Fin.ext (congrArg (@Fin.val n) e)
  have hj : Function.Injective g := fun i j e => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val n) e))
  have hm {A : Square d} (h : A*D = 0) (l : Fin s → Fin n) : A * D.submatrix id l = 0 := by
    ext i j
    exact congrArg (fun M : Block ℂ d n => M i (l j)) h
  refine ⟨D.submatrix id f,D.submatrix id g,?_,?_,?_,fun i j => hf i _,fun i j => hf i _,
    hm hx f,hm hx g,hm hy f,hm hy g⟩
  · ext i j
    simp only [pick_columns hd,hi.eq_iff,Matrix.one_apply]
  · ext i j
    simp only [pick_columns hd,hj.eq_iff,Matrix.one_apply]
  · ext i j
    have h : f i ≠ g j := by
      intro e
      have : i.val = s + j.val := congrArg (@Fin.val n) e
      omega
    rw [pick_columns hd,ite_eq_right h,Matrix.zero_apply]

end BoundaryDomains.Bounds.Panels
