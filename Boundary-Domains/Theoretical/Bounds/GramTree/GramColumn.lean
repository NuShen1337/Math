import Theoretical.Bounds.LengthForms.NormColumn

/-! # Normalizing a pivot row by its positive diagonal entry -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} [Fintype ι] {M N : Matrix ι ι ℂ} {E : Matrix ι (Fin 1) ℂ}
  {R : Matrix (Fin 1) ι ℂ} {Z : Matrix (Fin d) ι ℂ}

theorem pivot (h : M.PosSemidef) (hf : Entries F M) (hn : M ≠ 0) :
    ∃ (E : Matrix ι (Fin 1) ℂ) (R : Matrix (Fin 1) ι ℂ) (x : ℂ), 0 < x ∧
      F.admits x ∧ Entries F E ∧ Entries F R ∧ Eᴴ*M = x • R ∧ R*E = 1 := by
  obtain ⟨i,hi⟩ := positive_diagonal h hn
  let E : Matrix ι (Fin 1) ℂ := of fun j _ => if j = i then 1 else 0
  let R := (M i i)⁻¹ • (Eᴴ*M)
  have he : Entries F E := by
    intro j l
    simp only [E,of_apply]
    split
    · exact F.one
    exact F.zero
  have hg : Eᴴ*M*E = M i i • (1 : Square 1) := by
    ext u v
    have hv : u = v := Subsingleton.elim _ _
    subst v
    simp [Matrix.mul_apply,E]
  refine ⟨E,R,M i i,hi,hf _ _,he,?_,?_,?_⟩
  · exact fun j k => Coeff.mul (Coeff.inv (hf i i))
      (Coeff.product (A:=Eᴴ) (fun u v => Coeff.conj (he v u)) hf j k)
  · unfold R
    rw [smul_inv_smul₀ hi.ne']
  unfold R
  rw [Matrix.smul_mul,hg,inv_smul_smul₀ hi.ne']

end BoundaryDomains.Bounds.Bag
