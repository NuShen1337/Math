import Statement.Bounds.GramTree.GramTreeData
import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Foundations.Tables.Edge

/-! # Discarding orthonormal columns over the same coefficient field -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem last_column {B : Block ℂ (n+k) n} {Z : Block ℂ (n+k) 1}
    (hb : Entries F B) (hz : Entries F Z) (hi : Bᴴ*B = 1) (ho : Bᴴ*Z = 0) :
    ∃ T : Block ℂ k 1, Entries F T ∧ Tᴴ*T = Zᴴ*Z := by
  let e : Fin n → Fin (n+k) := fun i => finSumFinEquiv (Sum.inl i)
  let g : Fin k → Fin (n+k) := fun i => finSumFinEquiv (Sum.inr i)
  let J := (1 : Square (n+k)).submatrix (⇑(Equiv.refl (Fin (n+k)))) e
  have hj : Entries F J := fun _ _ => admits_one_matrix _ _ _
  have hg : Jᴴ*J = 1 := by
    unfold J
    rw [conjTranspose_submatrix,conjTranspose_one,
      one_submatrix_mul _ (Equiv.refl _)]
    exact submatrix_one e (finSumFinEquiv.injective.comp Sum.inl_injective)
  obtain ⟨V,hv,hb'⟩ := Alignment.align hb hj (hi.trans hg.symm)
  let X := V.val*Z
  have hc : V.valᴴ*V.val = 1 := V.property.1
  have hh : Xᴴ*X = Zᴴ*Z := by
    unfold X
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V.valᴴ,hc,Matrix.one_mul]
  have hzero : Jᴴ*X = 0 := by
    unfold X
    rw [← hb',conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V.valᴴ,
      hc,Matrix.one_mul,ho]
  unfold J at hzero
  rw [conjTranspose_submatrix,conjTranspose_one,
    one_submatrix_mul _ (Equiv.refl _)] at hzero
  have he : ∀ i j, X (e i) j = 0 :=
    fun i j => congrArg (fun A : Block ℂ n 1 => A i j) hzero
  refine ⟨X.submatrix g id,fun i j => Coeff.product hv hz _ _,?_⟩
  rw [← hh]
  ext i j
  unfold e at he
  let f : Fin n ⊕ Fin k ≃ Fin (n+k) := finSumFinEquiv
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp f,
    Fintype.sum_sum_type]
  simp only [conjTranspose_apply,submatrix_apply,id_eq,f,he,
    star_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

end BoundaryDomains.Bounds.Bag
