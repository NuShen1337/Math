import Theoretical.Bounds.Panel.FrameRemainder
import Theoretical.Inverse.Forms.AmplifiedTables

/-! # Using the same amplification for every pair of axes -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem lift_residue (hp : IsProjection P) (hq : IsProjection Q) (ho : P*Q=0)
    (fp : Entries F P) (fq : Entries F Q) (hr : P.rank = s) (hr' : Q.rank = s) (hl : 4*s ≤ d) :
    ∃ (n : ℕ) (D : Block ℂ (d * Factor.copies F) n),
      Dᴴ*D=1 ∧ Entries F D ∧ amplify (Factor.copies F) P * D=0 ∧
      amplify (Factor.copies F) Q * D=0 ∧ 2*(s*Factor.copies F) ≤ n := by
  obtain ⟨hu,hx,hy,hg⟩ := remainder hp hq ho
  obtain ⟨D,fd,hd,hD⟩ := Compiler.basis_at_rank hu ((Entries.one F).sub (fp.add fq)) rfl
  change plane D = _ at hD
  have he {A : Square d} (h : A*(1-(P+Q)) = 0) : amplify (Factor.copies F) A * D = 0 := by
    have e := congrArg (amplify (Factor.copies F)) h
    rw [amplify_mul,map_zero,← hD] at e
    calc
      _ = amplify (Factor.copies F) A * (plane D * D) := by rw [plane_fixed hd]
      _ = 0 := by rw [← Matrix.mul_assoc,e,Matrix.zero_mul]
  refine ⟨_,D,hd,fd,he hx,he hy,?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end BoundaryDomains.Bounds.Panels
