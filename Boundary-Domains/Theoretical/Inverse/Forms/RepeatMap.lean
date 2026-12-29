import Statement.Inverse.Programs.FactorData
import Theoretical.Foundations.Tables.Amplification

/-! # Rectangular matrices on the repeated coordinate space -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem repeat_entry (k : ℕ) (A : Block ℂ m n) (i : Fin m) (j : Fin n) (s t : Fin k) :
    repeatMap k A (finProdFinEquiv (i,s)) (finProdFinEquiv (j,t)) =
      if s=t then A i j else 0 := by
  rw [repeatMap,reindex_apply,submatrix_apply,Equiv.symm_apply_apply,
    Equiv.symm_apply_apply,blockDiagonal_apply]

theorem repeat_mul (k : ℕ) (A : Block ℂ m n) (B : Block ℂ n r) :
    repeatMap k (A*B) = repeatMap k A * repeatMap k B := by
  unfold repeatMap
  rw [blockDiagonal_mul (fun _ => A) (fun _ => B)]
  exact (submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _).symm

theorem repeat_star (k : ℕ) (A : Block ℂ m n) :
    repeatMap k Aᴴ = (repeatMap k A)ᴴ := by
  rw [repeatMap,repeatMap,conjTranspose_reindex,blockDiagonal_conjTranspose]

theorem repeat_one (k d : ℕ) : repeatMap k (1 : Square d) = 1 := by
  change reindex finProdFinEquiv finProdFinEquiv
    (blockDiagonal (1 : Fin k → Square d)) = _
  rw [blockDiagonal_one,reindex_apply,submatrix_one_equiv]

theorem repeat_field (k : ℕ) {A : Block ℂ m n} (hf : ∀ i j, F.admits (A i j))
    (i : Fin (m*k)) (j : Fin (n*k)) : F.admits (repeatMap k A i j) := by
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [repeat_entry]
  split
  · exact hf _ _
  · exact F.zero

theorem repeat_eq (k : ℕ) (A : Square d) : repeatMap k A = amplify k A := by
  rfl

theorem stack_rows {A : Block ℂ m n} {B : Block ℂ k n}
    (ha : ∀ i j, F.admits (A i j)) (hb : ∀ i j, F.admits (B i j)) :
    ∃ Y : Block ℂ (m+k) n, (∀ i j, F.admits (Y i j)) ∧ Yᴴ*Y = Aᴴ*A+Bᴴ*B := by
  let X : Matrix (Fin m ⊕ Fin k) (Fin n) ℂ := Matrix.of (Sum.elim A B)
  refine ⟨X.submatrix finSumFinEquiv.symm id,?_,?_⟩
  · intro i j
    rw [submatrix_apply]
    cases finSumFinEquiv.symm i
    · exact ha _ _
    · exact hb _ _
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
    ext i j
    simp [Matrix.mul_apply,Fintype.sum_sum_type,X]
    rfl

end BoundaryDomains.Factor
