import Statement.Foundations.Reader.CliqueData
import Theoretical.Foundations.Similarity.PortMap
import Theoretical.Foundations.Similarity.TriangleCompression

/-! # Summing copies of a similarity along two decompositions -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {F : Coeff} {K A B D E U : Square d} {R : Question d}
variable {Z : Answer → Block ℂ d m}

variable {ι : Type} {P Q L : Square d} {S T X Y : Table ι d}

theorem AxisMap.disjoint_left (hx : AxisMap P A U) (hy : AxisMap P B E) (ho : A*B=0) :
    Uᴴ*E=0 := by
  calc
    _ = Uᴴ*(A*B)*E := by rw [← Matrix.mul_assoc,hx.adjoint.right,Matrix.mul_assoc,hy.left]
    _ = _ := by rw [ho,Matrix.mul_zero,Matrix.zero_mul]

theorem scaled_copy (hx : AxisMap P A U) (hy : AxisMap Q B E)
    (hl : P*L=L) (hg : Lᴴ*L=(3:ℂ) • Q) :
    (U*L*Eᴴ)ᴴ*(U*L*Eᴴ) = (3:ℂ) • B := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ,hx.source,← Matrix.mul_assoc P,hl,
    ← Matrix.mul_assoc Lᴴ,hg,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc,hy.right,hy.target]

theorem disjoint_copies (hx : AxisMap P A U) (hy : AxisMap P B E) (ho : A*B=0)
    (C D L : Square d) : (U*L*Cᴴ)ᴴ*(E*L*Dᴴ)=0 := by
  rw [conjTranspose_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ,hx.disjoint_left hy ho,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]

theorem sum_similarity [Fintype ι] (hs : Clique S) (ht : (∑ i, T i) = 1)
    (hx : ∀ i, AxisMap P (S i) (X i)) (hy : ∀ i, AxisMap Q (T i) (Y i))
    (hX : ∀ i, Entries F (X i)) (hY : ∀ i, Entries F (Y i))
    (hL : Entries F L) (hl : P*L=L) (hg : Lᴴ*L=(3:ℂ) • Q) :
    ∃ M : Square d, Entries F M ∧ Mᴴ*M=(3:ℂ) • (1 : Square d) := by
  let D (i) := X i * L * (Y i)ᴴ
  refine ⟨∑ i, D i,Entries.sum _ (fun i _ => ((hX i).mul hL).mul (hY i).star),?_⟩
  rw [conjTranspose_sum,Matrix.sum_mul,← ht,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single i]
  · exact scaled_copy (hx i) (hy i) hl hg
  · intro j _ hj
    exact disjoint_copies (hx i) (hx j) (hs.orth _ _ hj.symm) _ _ _
  · simp

end BoundaryDomains.Reader
