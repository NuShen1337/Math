import Statement.Inverse.Compiler.AxisData
import Theoretical.Foundations.Reader.CliqueRank
import Theoretical.Foundations.Coefficients.Alignment
import Statement.Foundations.Groups.GroupData

/-! # The eleven orthogonal blocks and private frame completion -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem standard_orthogonal (m : ℕ) : Orthogonal (standard m) := by
  constructor
  intro i j
  ext a b
  rw [Matrix.mul_apply]
  simp only [standard,conjTranspose_apply,Matrix.of_apply,apply_ite star,star_one,star_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Equiv.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases h : i = j <;> simp [h,Matrix.one_apply]

theorem Orthogonal.iso (h : Orthogonal Z) (i : Axis) : (Z i)ᴴ * Z i = 1 := by
  rw [h.gram,ite_eq_left rfl]

theorem plane_proj (h : Aᴴ * A = 1) : IsProjection (plane A) := by
  constructor
  · rw [plane,conjTranspose_mul,conjTranspose_conjTranspose]
  · rw [plane,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,h,Matrix.one_mul]

theorem plane_rank (h : Aᴴ * A = 1) : (plane A).rank = m := by
  rw [plane,rank_self_mul_conjTranspose,← rank_conjTranspose_mul_self,h,rank_one,Fintype.card_fin]

theorem Orthogonal.clique (h : Orthogonal Z) : Clique (spaces Z) := by
  refine ⟨fun i => plane_proj (h.iso i),fun i j hn => ?_⟩
  rw [spaces,spaces,plane,plane,Matrix.mul_assoc,← Matrix.mul_assoc (Z i)ᴴ,
    h.gram,ite_eq_right hn,Matrix.zero_mul,Matrix.mul_zero]

theorem Orthogonal.space_rank (h : Orthogonal Z) (i : Axis) : (spaces Z i).rank = m := by
  exact plane_rank (h.iso i)

theorem Orthogonal.full {Z : Axes (11*m) m} (h : Orthogonal Z) :
    totalRank (spaces Z) = 11*m := by
  simp [totalRank,h.space_rank,Axis]

theorem Orthogonal.cover {Z : Axes (11*m) m} (h : Orthogonal Z) :
    (∑ i, spaces Z i) = 1 := by
  exact h.clique.full_iff.mp h.full

theorem Orthogonal.move (h : Orthogonal Z) (U : Forms.Frame d) :
    Orthogonal (fun i => U.val * Z i) := by
  constructor
  intro i j
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,
    ← star_eq_conjTranspose,U.property.1,Matrix.one_mul,h.gram]

theorem private_frame {A : Block ℂ (11*m) m} (h : Aᴴ * A = 1) :
    ∃ Z : Axes (11*m) m, Orthogonal Z ∧ Z 0 = A := by
  have he : (standard m 0)ᴴ * standard m 0 = Aᴴ*A := ((standard_orthogonal m).iso 0).trans h.symm
  obtain ⟨U,-,hu⟩ := Alignment.align (F := .complex) (fun _ _ => trivial) (fun _ _ => trivial) he
  exact ⟨_,(standard_orthogonal m).move U,hu⟩

end BoundaryDomains.Compiler
