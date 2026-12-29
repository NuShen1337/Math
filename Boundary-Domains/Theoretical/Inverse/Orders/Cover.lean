import Statement.Inverse.Construction.Definitions
import Mathlib.Tactic.NoncommRing

/-! # Rank accounting for switches and cyclic division

The cover identity does not require commutation. The commutator cost
survives even for arbitrary right factors, before imposing unitarity.
-/

noncomputable section
namespace BoundaryDomains

open Matrix Module
open scoped Matrix
variable {d n m : ℕ}

theorem rank_add_bound (A B : Block ℂ d n) :
    (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank,mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_bound {ι : Type*} (s : Finset ι) (A : ι → Block ℂ d n) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (rank_add_bound _ _).trans (Nat.add_le_add_left ih _)

/-- The dimension of the one-eigenspace bounds the rank saving. -/
theorem switch_loss (f Y : Square d) :
    f.rank ≤ (f*(1-Y)).rank + finrank ℂ (1-Y).mulVecLin.ker := by
  let A := (1-Y).mulVecLin
  let B := f.mulVecLin
  let C := B.comp A.range.subtype
  have he : (f*(1-Y)).rank = finrank ℂ C.range := by
    rw [Matrix.rank,mulVecLin_mul,LinearMap.range_comp]
    unfold C
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hker : finrank ℂ C.ker ≤ finrank ℂ B.ker := by
    let i : C.ker →ₗ[ℂ] B.ker :=
      { toFun x := ⟨x.val.val,x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.finrank_le_finrank_of_injective (f := i)
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : B.ker => z.val) h))
  rw [he]
  change finrank ℂ B.range ≤ finrank ℂ C.range + finrank ℂ A.ker
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  have hc := C.finrank_range_add_finrank_ker
  omega

/-- An invertible arithmetic test pays for all savings at once. -/
theorem switch_compensation {ι : Type*} (s : Finset ι) (f : ι → Square d) (Y H : Square d)
    (hh : IsUnit H.det) :
    (∑ i ∈ s, (f i).rank) ≤
      (∑ i ∈ s, (f i * (1-Y)).rank) + s.card * (H*Y).rank := by
  rw [rank_mul_eq_right_of_isUnit_det _ _ hh,← smul_eq_mul,← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : f i * (1-Y) + f i * Y = f i := by rw [← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
  exact (congrArg Matrix.rank he.symm).le.trans ((rank_add_bound _ _).trans
    (Nat.add_le_add_left (rank_mul_le_right (f i) Y) (f i * (1-Y)).rank))

theorem commutator_power (f V : Square d) (j : ℕ) :
    (f*V^j - V^j*f).rank ≤ j*(f*V-V*f).rank := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : f*V^(j+1) - V^(j+1)*f =
        (f*V^j - V^j*f)*V + V^j*(f*V-V*f) := by rw [pow_succ]; noncomm_ring
    rw [he,Nat.succ_mul]
    exact (rank_add_bound _ _).trans (Nat.add_le_add
      ((rank_mul_le_left _ _).trans ih) (rank_mul_le_right _ _))

/-- W j can be the inverse of V^j. The identity also holds for independent
right factors, making the absence of a cyclicity assumption explicit. -/
theorem cover_identity (m : ℕ) (f Y V : Square d) (W : ℕ → Square d) :
    (2:ℂ) • f =
      f*((2:ℂ) • (1 : Square d) - ∑ j ∈ Finset.range m, V^j*Y*W j) +
      (∑ j ∈ Finset.range m, V^j*(f*Y)*W j) +
      (∑ j ∈ Finset.range m, (f*V^j - V^j*f)*Y*W j) := by
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_sum,add_assoc,
    ← Finset.sum_add_distrib]
  have he (j : ℕ) : V^j*(f*Y)*W j + (f*V^j - V^j*f)*Y*W j = f*(V^j*Y*W j) := by
    noncomm_ring
  simp_rw [he]
  abel

theorem cover_rank (m : ℕ) (f Y V : Square d) (W : ℕ → Square d) :
    f.rank ≤ ((2:ℂ) • (1 : Square d) - ∑ j ∈ Finset.range m, V^j*Y*W j).rank +
      m*(f*Y).rank + m.choose 2 * (f*V-V*f).rank := by
  let E := (2:ℂ) • (1 : Square d) - ∑ j ∈ Finset.range m, V^j*Y*W j
  have h₁ : (∑ j ∈ Finset.range m, V^j*(f*Y)*W j).rank ≤ m*(f*Y).rank := by
    apply (rank_sum_bound _ _).trans
    simpa using (Finset.sum_le_sum (s := Finset.range m)
      (fun j _ => (rank_mul_le_left _ (W j)).trans (rank_mul_le_right (V^j) (f*Y))))
  have h₂ : (∑ j ∈ Finset.range m, (f*V^j - V^j*f)*Y*W j).rank ≤
      m.choose 2 * (f*V-V*f).rank := by
    apply (rank_sum_bound _ _).trans
    have hs (n : ℕ) : ∑ j ∈ Finset.range n, j = n.choose 2 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ n 1,Nat.choose_one_right,add_comm]
    rw [← hs,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (commutator_power f V j))
  have hf : f.rank = ((2:ℂ) • f).rank :=
    (rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2:ℂ) ≠ 0))).symm
  rw [hf,cover_identity m f Y V W]
  exact (rank_add_bound _ _).trans (Nat.add_le_add ((rank_add_bound _ _).trans
    (Nat.add_le_add (rank_mul_le_right f E) h₁)) h₂)

/-- One discrepancy per letter, with repetitions charged separately.
The inclusion J can be rectangular, as in the limiting switch. -/
theorem word_rank {ι : Type*} (X : ι → Square d) (U : ι → Square n)
    (J : Block ℂ d n) (w : List ι) :
    ((w.map X).prod * J - J * (w.map U).prod).rank ≤
      (w.map fun i => (X i * J - J * U i).rank).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    have he (A : Square d) (B : Square n) :
        X i * A * J - J * (U i * B) =
          (X i * J - J * U i) * B + X i * (A * J - J * B) := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
      abel
    rw [he]
    exact (rank_add_bound _ _).trans
      (Nat.add_le_add (rank_mul_le_left _ _) ((rank_mul_le_right _ _).trans ih))

theorem inverse_letter_rank (X X' : Square d) (U U' : Square n) (J : Block ℂ d n)
    (hx : X' * X = 1) (hu : U * U' = 1) :
    (X' * J - J * U').rank ≤ (X * J - J * U).rank := by
  have he : X' * J - J * U' = (-X') * (X * J - J * U) * U' := by
    rw [Matrix.neg_mul,Matrix.mul_sub,← Matrix.mul_assoc,hx,Matrix.one_mul,
      Matrix.neg_mul,Matrix.sub_mul,Matrix.mul_assoc X',Matrix.mul_assoc J,hu,Matrix.mul_one]
    abel
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- A polynomial is a finite family of scalar multiples of words.
The alphabet can contain both a unitary and its inverse. -/
theorem polynomial_rank {ι κ : Type*} (X : ι → Square d) (U : ι → Square n)
    (J : Block ℂ d n) (s : Finset κ) (c : κ → ℂ) (w : κ → List ι) :
    ((∑ a ∈ s, c a • ((w a).map X).prod) * J -
       J * (∑ a ∈ s, c a • ((w a).map U).prod)).rank ≤
        ∑ a ∈ s, ((w a).map fun i => (X i * J - J * U i).rank).sum := by
  rw [Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib]
  apply (rank_sum_bound _ _).trans
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  by_cases h : c a = 0
  · simp [h]
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h)]
  exact word_rank X U J (w a)

/-- Read out a test from an isometry J into the one-eigenspace of Y.
The discrepancy budget can be supplied by polynomial_rank. -/
theorem switch_readout (X Y : Square d) (U : Square n) (J : Block ℂ d n)
    (hj : Jᴴ * J = 1) (hy : Y * J = J) :
    U.rank ≤ (X*Y).rank + (X*J-J*U).rank := by
  have h₁ : U.rank ≤ (J*U).rank := by
    have h := rank_mul_le_right Jᴴ (J*U)
    rwa [← Matrix.mul_assoc,hj,Matrix.one_mul] at h
  have h₂ : (X*J).rank ≤ (X*Y).rank := by
    have h := rank_mul_le_left (X*Y) J
    rwa [Matrix.mul_assoc,hy] at h
  have h₃ : J*U = X*J + (-1:ℂ) • (X*J-J*U) := by simp
  refine h₁.trans ((congrArg Matrix.rank h₃).le.trans ((rank_add_bound _ _).trans ?_))
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (show (-1:ℂ) ≠ 0 by norm_num))]
  exact Nat.add_le_add_right h₂ _

end BoundaryDomains
