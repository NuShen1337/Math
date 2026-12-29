import Statement.Foundations.Reader.JointData
import Theoretical.Foundations.Reader.AxisLaws
import Theoretical.Foundations.Reader.CellEvent

/-! # Adapting the second basis to the prescribed partial isometry -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

theorem axis_basis (hp : IsProjection P) (h : P.rank = m) :
    ∃ V : Block ℂ d m, Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  subst m
  exact hp.basis

theorem chosen_bases (h : Resolution K R) (he : ∀ i, (R i).rank = m)
    (hu : AxisMap (R (false,false)) (R (true,false)) U) :
    ∃ Z : Answer → Block ℂ d m, Bases R Z ∧ Z (true,false) = U * Z (false,false) := by
  choose Y hy hz using fun i => axis_basis (h.proj i) (he i)
  let Z (i : Answer) := if i = (true,false) then U*Y (false,false) else Y i
  refine ⟨Z,⟨?_,?_⟩,by simp [Z]⟩
  · intro i
    unfold Z
    split
    · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (_ᴴ) Uᴴ,hu.source,
        ← hz,← Matrix.mul_assoc,hy,Matrix.one_mul,hy]
    · exact hy _
  · intro i
    unfold Z
    split
    · subst i
      rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U _ (_ᴴ),hz,hu.right,hu.target]
    · exact hz _

theorem Bases.support (h : Bases R Z) (i : Answer) : R i * Z i = Z i := by
  rw [← h.span,Matrix.mul_assoc,h.iso,Matrix.mul_one]

theorem Bases.reverse (h : Bases R Z) (i : Answer) : (Z i)ᴴ * R i = (Z i)ᴴ := by
  rw [← h.span,← Matrix.mul_assoc,h.iso,Matrix.one_mul]

theorem Bases.gram (h : Bases R Z) (hr : Resolution K R) (i j : Answer) :
    (Z i)ᴴ * Z j = if i = j then 1 else 0 := by
  split
  · subst j
    exact h.iso i
  · rename_i hn
    calc
      _ = (Z i)ᴴ * (R i * R j) * Z j := by
        rw [← Matrix.mul_assoc,h.reverse,Matrix.mul_assoc,h.support]
      _ = 0 := by rw [hr.orth i j hn,Matrix.mul_zero,Matrix.zero_mul]

theorem Bases.cover (h : Bases R Z) (hr : Resolution K R) (i : Answer) :
    K * Z i = Z i := by
  calc
    K * Z i = K * (R i * Z i) := by rw [h.support]
    _ = Z i := by rw [← Matrix.mul_assoc,hr.answer_left,h.support]

theorem Bases.ext (h : Bases R Z) (hr : Resolution K R) (ha : A*K = A) (hb : B*K = B)
    (he : ∀ i, A * Z i = B * Z i) : A = B := by
  have hp (i) : A * R i = B * R i := by
    rw [← h.span,← Matrix.mul_assoc,he,Matrix.mul_assoc]
  rw [← ha,← hb,← hr.full]
  simp only [total,Matrix.mul_add,hp]

end BoundaryDomains.Reader
