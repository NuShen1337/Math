import Theoretical.Bounds.ExactTests.SupportReduction
import Theoretical.Bounds.ExactTests.TestBlocks
import Theoretical.Bounds.ExactTests.TestCount

/-! # Exact Gram tests with a count for each individual block -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {V : Type} {r : V → ℕ} {T : Finset (V × V)}

theorem real_frames [Fintype V] (T : Finset (V × V)) (X : Frames ℝ d r) (hx : Ortho X) :
    ∃ (m : ℕ) (Y : Frames ℝ m r), Ortho Y ∧ (∀ a ∈ T, cross Y a = cross X a) ∧
      m * (m+1) ≤ 2 * ((∑ v, r v * (r v+1) / 2) + ∑ a ∈ T, r a.1 * r a.2) := by
  classical
  let e := Fintype.equivFin (Σ v, Fin (r v))
  let D := LinearMap.pi fun v => (realPart (r v)).comp (block ℝ e v v)
  obtain ⟨m,Z,hZ,_,hm⟩ :=
    compress_real (D.prod (edges ℝ e T)) (columns e X)
  rw [real_count T r] at hm
  refine ⟨m,splitColumns e Z,?_,recover_edges e X Z (congrArg Prod.snd hZ),hm⟩
  intro v
  have he := congrFun (congrArg Prod.fst hZ) v
  change realPart (r v) (block ℝ e v v (Zᴴ*Z)) =
    realPart (r v) (block ℝ e v v ((columns e X)ᴴ * columns e X)) at he
  rw [block_split,block_columns,hx v] at he
  exact read_real (posSemidef_conjTranspose_mul_self _).isHermitian isHermitian_one he

theorem complex_frames [Fintype V] (T : Finset (V × V)) (X : Frames ℂ d r) (hx : Ortho X) :
    ∃ (m : ℕ) (Y : Frames ℂ m r), Ortho Y ∧ (∀ a ∈ T, cross Y a = cross X a) ∧
      m^2 ≤ (∑ v, (r v)^2) + 2 * ∑ a ∈ T, r a.1 * r a.2 := by
  classical
  let e := Fintype.equivFin (Σ v, Fin (r v))
  let D := LinearMap.pi fun v => (complexPart (r v)).comp (block ℂ e v v)
  obtain ⟨m,Z,hZ,_,hm⟩ :=
    compress_complex (D.prod (edges ℂ e T)) (columns e X)
  rw [complex_count T r] at hm
  refine ⟨m,splitColumns e Z,?_,recover_edges e X Z (congrArg Prod.snd hZ),hm⟩
  intro v
  have he := congrFun (congrArg Prod.fst hZ) v
  change complexPart (r v) (block ℂ e v v (Zᴴ*Z)) =
    complexPart (r v) (block ℂ e v v ((columns e X)ᴴ * columns e X)) at he
  rw [block_split,block_columns,hx v] at he
  exact read_complex (posSemidef_conjTranspose_mul_self _).isHermitian isHermitian_one he

end BoundaryDomains.Bounds.Reduction
