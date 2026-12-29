import Theoretical.Foundations.Coefficients.Alignment

/-! # Placing each new bag in the same space as its predecessors -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Alignment
open scoped Matrix ComplexOrder

variable {d : ℕ} {F : Coeff} {ι : Type}

theorem insert_bag {A B : Matrix (Fin d) ι ℂ}
    (ha : ∀ i j, F.admits (A i j)) (hb : ∀ i j, F.admits (B i j))
    (s : Finset ι) (used : ι → Prop)
    (h : ∀ i ∈ s, used i → ∀ j ∈ s, used j → (Aᴴ*A) i j = (Bᴴ*B) i j) :
    ∃ X : Matrix (Fin d) ι ℂ, (∀ i j, F.admits (X i j)) ∧
      (∀ i, used i → X.col i = A.col i) ∧
      (∀ i ∈ s, ∀ j ∈ s, (Xᴴ*X) i j = (Bᴴ*B) i j) := by
  classical
  obtain ⟨U,hU,hu⟩ := match_on hb ha (s.filter used) (by
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    exact (h i hi hi' j hj hj').symm)
  let X := Matrix.of fun i j => if used j then A i j else (U.val*B) i j
  have ha' (i) (hi : used i) : X.col i = A.col i := by
    ext k
    simp [X,hi]
  have hb' (i) (hi : i ∈ s) : X.col i = (U.val*B).col i := by
    by_cases h : used i
    · exact (ha' i h).trans (hu i (Finset.mem_filter.mpr ⟨hi,h⟩)).symm
    · ext k
      simp [X,h]
  have he : (U.val*B)ᴴ*(U.val*B) = Bᴴ*B := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,← star_eq_conjTranspose,
      U.property.1,Matrix.one_mul]
  refine ⟨X,?_,ha',?_⟩
  · intro i j
    simp only [X,of_apply]
    split
    · exact ha i j
    · exact Coeff.product hU hb i j
  · intro i hi j hj
    rw [← he,gram_entry,gram_entry,hb' i hi,hb' j hj]

theorem glue_factors (s : ℕ → Finset ι) (B : ℕ → Matrix (Fin d) ι ℂ) (n : ℕ)
    (hb : ∀ k < n, ∀ i j, F.admits (B k i j))
    (hparent : ∀ k < n, 0 < k → ∃ p < k,
      (∀ i ∈ s k, (∃ j < k, i ∈ s j) → i ∈ s p) ∧
      (∀ i ∈ s k, i ∈ s p → ∀ j ∈ s k, j ∈ s p →
        ((B p)ᴴ*B p) i j = ((B k)ᴴ*B k) i j)) :
    ∃ X : Matrix (Fin d) ι ℂ, (∀ i j, F.admits (X i j)) ∧
      ∀ k < n, ∀ i ∈ s k, ∀ j ∈ s k, (Xᴴ*X) i j = ((B k)ᴴ*B k) i j := by
  induction n with
  | zero => exact ⟨0,fun _ _ => F.zero,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨A,ha,hA⟩ := ih (fun j hj => hb j (by omega)) (fun j hj => hparent j (by omega))
    let used := fun i => ∃ j < k, i ∈ s j
    obtain ⟨X,hX,hfix,hnew⟩ := insert_bag ha (hb k (by omega)) (s k) used (by
      intro i hi hui j hj huj
      have hk : 0 < k := by obtain ⟨l,hl,_⟩ := hui; omega
      obtain ⟨p,hp,hinc,hm⟩ := hparent k (by omega) hk
      exact (hA p hp i (hinc i hi hui) j (hinc j hj huj)).trans
        (hm i hi (hinc i hi hui) j hj (hinc j hj huj)))
    refine ⟨X,hX,?_⟩
    intro l hl i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h|rfl
    · rw [← hA l h i hi j hj,gram_entry,gram_entry,hfix i ⟨l,h,hi⟩,hfix j ⟨l,h,hj⟩]
    · exact hnew i hi j hj

end BoundaryDomains.Bounds
