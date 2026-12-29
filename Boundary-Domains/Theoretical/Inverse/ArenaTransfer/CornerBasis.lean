import Theoretical.Inverse.ArenaTransfer.GroupLabels
import Theoretical.Inverse.MatrixDimension.MatrixRange
import Theoretical.Foundations.Corners.CornerRead

/-! # Reading partial answer rows in a common projection -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

variable {P : Square d} {g : Fin (m*n) → Square d}
variable {M : Strategy m n d} {U : Block ℂ d k}

theorem partial_entry_orthogonal (hg : Partial (expandedGame G) P g)
    {i j : Fin (m*n)} (h : i ≠ j) (hq : source i = source j) : g i * g j = 0 := by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · exact hg.apart _ ((inside_question G i j).mpr ⟨hlt,hq⟩)
  have he := hg.apart _ ((inside_question G j i).mpr ⟨hgt,hq.symm⟩)
  have hh := congrArg Matrix.conjTranspose he
  rwa [conjTranspose_mul,(Free.matrix_proj.mp (hg.proj i)).hermitian,
    (Free.matrix_proj.mp (hg.proj j)).hermitian,conjTranspose_zero] at hh

theorem partial_entry_row (hg : Partial (expandedGame G) P g) (x : Fin m) :
    Clique (rowEntries g x) := by
  refine ⟨fun a => Free.matrix_proj.mp (hg.proj (entry x a)),?_⟩
  intro a b hab
  apply partial_entry_orthogonal hg
  · intro h
    exact hab (Prod.mk.inj (finProdFinEquiv.injective h)).2
  · rw [source_entry,source_entry]

theorem corner_joint_trace {A B : Square d} (hU : U*Uᴴ = P) (ha : P*A = A) (hb : P*B = B) :
    (Uᴴ*A*U * (Uᴴ*B*U)).trace = (A*B).trace := by
  rw [corner_identity hU hb,trace_mul_comm,← Matrix.mul_assoc,hU,← Matrix.mul_assoc,ha]

end BoundaryDomains.Controller
