import Theoretical.Bounds.LocalRing.PrimeBase

/-! # Matrix products and congruence subgroups -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem integral_identity (p s : ℕ) : rationalAt p (1 : Mat s) := by
  intro i j
  rw [one_apply]
  split
  · exact local_one _
  exact local_zero _

theorem rationalAt.mul (ha : rationalAt p A) (hb : rationalAt p B) : rationalAt p (A*B) := by
  intro i j
  rw [mul_apply]
  exact local_sum (fun z => (ha i z).mul (hb z j))

theorem rationalAt.power (ha : rationalAt p A) (n : ℕ) : rationalAt p (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact integral_identity _ _
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem vanishes.mul (ha : vanishes p m A) (hb : rationalAt p B) :
    vanishes p m (A*B) := by
  intro i j
  rw [mul_apply]
  exact multiple_sum (fun z => (ha i z).mul (hb z j))

theorem vanishes.add (ha : vanishes p m A) (hb : vanishes p m B) :
    vanishes p m (A+B) := by
  exact fun i j => (ha i j).add (hb i j)

theorem identity_level (p m s : ℕ) : (1 : Mat s) ∈ level p m s := by
  refine ⟨⟨by simp,det_one⟩,integral_identity _ _,?_⟩
  rw [sub_self]
  exact fun _ _ => multiple_zero _ _

theorem level_transpose (ha : A ∈ level p m s) : Aᵀ ∈ level p m s := by
  refine ⟨⟨?_,(det_transpose A).trans ha.1.2⟩,fun i j => ha.2.1 j i,?_⟩
  · rw [transpose_transpose]
    exact mul_eq_one_comm.mp ha.1.1
  rw [← show (1 : Mat s)ᵀ = 1 by simp,← transpose_sub]
  exact fun i j => ha.2.2 j i

theorem level_mul (ha : A ∈ level p m s) (hb : B ∈ level p m s) :
    A*B ∈ level p m s := by
  refine ⟨⟨?_,by rw [det_mul,ha.1.2,hb.1.2,one_mul]⟩,ha.2.1.mul hb.2.1,?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,ha.1.1,one_mul,hb.1.1]
  rw [show A*B-1 = (A-1)*B+(B-1) by rw [sub_mul,one_mul]; abel]
  exact (ha.2.2.mul hb.2.1).add hb.2.2

theorem level_pow (ha : A ∈ level p m s) (k : ℕ) : A^k ∈ level p m s := by
  induction k with
  | zero => rw [pow_zero]; exact identity_level _ _ _
  | succ k ih => rw [pow_succ]; exact level_mul ih ha

end BoundaryDomains.Bounds.Congruence
