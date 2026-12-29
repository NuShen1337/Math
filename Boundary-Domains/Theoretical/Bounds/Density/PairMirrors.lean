import Theoretical.Bounds.Density.SphereMax

/-! # Products of arbitrary reflections lie in the closure -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem axis_level (p : ℕ) (i : Fin s) : rationalAt p (mirror (basis i)) := by
  apply local_mirror (basis_local _ _)
  rw [basis_unit,div_one]
  exact ⟨0,2,by norm_num⟩

theorem mirror_conjugate (ha : Aᵀ*A = 1) (x : Fin s → ℝ) :
    mirror (A *ᵥ x) = A*mirror x*Aᵀ := by
  rw [mirror,mirror,preserve ha,mul_sub,mul_one,sub_mul,mul_eq_one_comm.mp ha,
    Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

theorem vanishes.transpose (ha : vanishes p m A) : vanishes p m Aᵀ := by
  exact fun i j => ha j i

theorem axis_conjugate (ha : A ∈ level p m s) (i : Fin s) :
    mirror (basis i)*A*mirror (basis i) ∈ level p m s := by
  let J := mirror (basis i)
  have hJ : J*J = 1 := mirror_sq _
  have ht : Jᵀ = J := mirror_symm _
  have hq := axis_level p i
  change J*A*J ∈ _
  refine ⟨⟨?_,?_⟩,(hq.mul ha.2.1).mul hq,?_⟩
  · rw [transpose_mul,transpose_mul,ht,Matrix.mul_assoc,← Matrix.mul_assoc _ (J*A),
      Matrix.mul_assoc Aᵀ,← Matrix.mul_assoc J J A,hJ,one_mul,ha.1.1,one_mul,hJ]
  · rw [det_mul,det_mul,ha.1.2,mul_one,← det_mul,hJ,det_one]
  have hn := (ha.2.2.mul hq).transpose.mul (B:=J) hq
  have h := hn.transpose
  rw [transpose_mul,transpose_transpose,ht,sub_mul,one_mul,mul_sub,
    ← Matrix.mul_assoc J A J,hJ] at h
  exact h

theorem closed_axis (ha : A ∈ closure (level p m s)) (i : Fin s) :
    mirror (basis i)*A*mirror (basis i) ∈ closure (level p m s) := by
  exact map_mem_closure (f:=fun B => mirror (basis i)*B*mirror (basis i))
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
    ha (fun _ h => axis_conjugate h i)

theorem pair_axis (hp : p.Prime) (hm : 0 < m) (hs : 5 ≤ s)
    (i : Fin s) (hx : x ⬝ᵥ x = 1) :
    mirror x*mirror (basis i) ∈ closure (level p m s) := by
  obtain ⟨A,ha,hh⟩ := maximum_axis hp hm hs i hx
  have h := closed_mul (closed_transpose ha) (closed_axis ha i)
  have ht := (closed_rotation ha).1
  have he : Aᵀ*mirror (basis i)*A = mirror x := by
    rw [← hh,mirror_conjugate ht,← Matrix.mul_assoc,← Matrix.mul_assoc,ht,one_mul,
      Matrix.mul_assoc,ht,Matrix.mul_one]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he] at h
  exact h

theorem axis_pair (hp : p.Prime) (hm : 0 < m) (hs : 5 ≤ s)
    (i : Fin s) (hx : x ⬝ᵥ x = 1) :
    mirror (basis i)*mirror x ∈ closure (level p m s) := by
  have h := closed_transpose (pair_axis hp hm hs i hx)
  rw [transpose_mul,mirror_symm,mirror_symm] at h
  exact h

end BoundaryDomains.Bounds.Congruence
