import Paper.Inverse.TraceAlgebra.ProductModels

/-! # Complex trace identities for arbitrary classes -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem tau_sub (w : Ultrafilter ℕ) (X Y : Product w) :
    tau w (X-Y) = tau w X - tau w Y := by
  rw [eq_sub_iff_add_eq,← tau_add,sub_add_cancel]

theorem scalar_star (w : Ultrafilter ℕ) (z : ℂ) :
    star (algebraMap ℂ (Product w) z) = algebraMap ℂ (Product w) (star z) := by
  rw [← (quotient (w : Filter ℕ)).commutes,← (quotient (w : Filter ℕ)).commutes,quotient_star]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one,star_smul,star_one,Algebra.algebraMap_eq_smul_one]

theorem tau_linear (w : Ultrafilter ℕ) (z : ℂ) (X : Product w) :
    tau w (z • X) = z * tau w X := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  rw [← map_smul]
  apply tendsto_nhds_unique (tau_limit _ _)
  exact ((tau_limit w A).const_mul z).congr (fun n =>
    (show z * mean (A.val n) = mean (z • (A.val n)) by
      rw [mean,mean,trace_smul,smul_eq_mul,mul_div_assoc]))

theorem tau_adjoint (w : Ultrafilter ℕ) (X : Product w) :
    tau w (star X) = star (tau w X) := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  rw [quotient_star]
  apply tendsto_nhds_unique (tau_limit _ _)
  exact (tau_limit w A).star.congr (fun n =>
    (show star (mean (A.val n)) = mean ((A.val n)ᴴ) by
      rw [mean,mean,trace_conjTranspose,star_div₀,star_natCast]))

end BoundaryDomains.Tracial
