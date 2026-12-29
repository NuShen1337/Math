import Statement.Inverse.RewardModel.Measuring
import Theoretical.Foundations.Coefficients.Realification

/-! # Doubling every complex answer preserves completeness and orthogonality -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open RealBlocks

theorem double_one (d : ℕ) : realify (1 : Square d) = 1 := by
  have he : doubled (1 : Square d) = 1 := by
    ext (i|i) (j|j) <;> simp [doubled,rePart,imPart,Matrix.one_apply] <;> split <;> simp_all
  change reindex finSumFinEquiv finSumFinEquiv (doubled (1 : Square d)) = _
  rw [he]
  ext i j
  simp [reindex_apply,Matrix.one_apply]

theorem double_entries (A : Square d) : Entries .real (realify A) := by
  intro i j
  change (doubled A (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)).im = 0
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [doubled,rePart,imPart]

theorem Perfect.doubled {f : Fin n → Square d} (h : Perfect G f) :
    Perfect G (fun i => realify (f i)) := by
  refine ⟨fun i => map_projection realify realify_mul realify_star (h.proj i),?_,?_,?_⟩
  · intro j
    rw [← map_sum,h.complete,double_one]
  · intro a ha
    rw [← realify_mul,h.within a ha,map_zero]
  · intro a ha
    rw [← realify_mul,h.across a ha,map_zero]

theorem Measurements.question {f : Fin n → Square d} (h : Measurements G f)
    (j : Fin q) : Resolved (G.answers j) f := by
  refine ⟨fun i _ => h.proj i,?_⟩
  intro i hi k hk hik
  have he := (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
  rcases lt_or_gt_of_ne hik with hl|hl
  · exact h.within (i,k) (mem_filter.mpr ⟨mem_univ _,hl,he⟩)
  · have hv := congrArg Matrix.conjTranspose (h.within (k,i)
      (mem_filter.mpr ⟨mem_univ _,hl,he.symm⟩))
    rwa [conjTranspose_mul,(h.proj i).hermitian,(h.proj k).hermitian,
      conjTranspose_zero] at hv

end BoundaryDomains.Payment
