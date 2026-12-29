import Theoretical.Foundations.Coefficients.Reflection

/-! # Simultaneous extension of a Gram isometry over each coefficient field -/

noncomputable section
namespace BoundaryDomains.Alignment

open Matrix
open scoped Matrix ComplexOrder

variable {d : ℕ} {F : Coeff} {u v w : Fin d → ℂ} {b : ℂ}

theorem identity_field (F : Coeff) (i j : Fin d) : F.admits ((1 : Square d) i j) := by
  rw [one_apply]
  split
  · exact F.one
  · exact F.zero

theorem one_column (hu : ∀ i, F.admits (u i)) (hv : ∀ i, F.admits (v i))
    (h : star u ⬝ᵥ u = star v ⬝ᵥ v) :
    ∃ U : unitary (Square d), (∀ i j, F.admits (U.val i j)) ∧ U.val *ᵥ u = v ∧
      ∀ z, star u ⬝ᵥ z = star v ⬝ᵥ z → U.val *ᵥ z = z := by
  by_cases e : u = v
  · exact ⟨1,identity_field F,(one_mulVec _).trans e,fun z _ => one_mulVec _⟩
  let w := u-v
  let b := star w ⬝ᵥ u
  have hw (i) : F.admits (w i) := Coeff.sub (hu i) (hv i)
  have hb : F.admits b := by
    obtain ⟨K,hk⟩ := Coeff.subfield F
    rw [← hk]
    exact K.sum_mem fun i _ => (hk _).mpr (Coeff.mul (Coeff.conj (hw i)) (hu i))
  have hn : b ≠ 0 := by
    intro he
    have hh : star w ⬝ᵥ w = b + star b := denominator h
    rw [he,star_zero,add_zero] at hh
    exact e (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hh))
  refine ⟨⟨_,reflection_unitary hn (denominator h)⟩,reflection_field hw hb,?_,?_⟩
  · rw [reflection_move,inv_mul_cancel₀ hn,one_smul,sub_sub_cancel]
  · intro z hz
    rw [reflection_move,star_sub,sub_dotProduct,hz,sub_self,mul_zero,zero_smul,sub_zero]

theorem gram_entry {ι : Type} (A : Matrix (Fin d) ι ℂ) (i j : ι) :
    (Aᴴ*A) i j = star (A.col i) ⬝ᵥ A.col j := by
  rfl

theorem match_on {ι : Type} {A B : Matrix (Fin d) ι ℂ}
    (ha : ∀ i j, F.admits (A i j)) (hb : ∀ i j, F.admits (B i j))
    (s : Finset ι) (h : ∀ i ∈ s, ∀ j ∈ s, (Aᴴ*A) i j = (Bᴴ*B) i j) :
    ∃ U : unitary (Square d), (∀ i j, F.admits (U.val i j)) ∧
      ∀ i ∈ s, (U.val*A).col i = B.col i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,identity_field F,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,hU,he⟩ := ih (fun j hj k hk =>
      h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    let X := U.val * A
    have hg : Xᴴ * X = Aᴴ * A := by
      unfold X
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,
        ← star_eq_conjTranspose,U.property.1,Matrix.one_mul]
    have hi (j) (hj : j ∈ insert i s) :
        star (X.col i) ⬝ᵥ X.col j = star (B.col i) ⬝ᵥ B.col j := by
      rw [← gram_entry,← gram_entry,hg]
      exact h i (Finset.mem_insert_self ..) j hj
    obtain ⟨V,hV,hm,hf⟩ := one_column (u := X.col i) (v := B.col i)
      (fun k => Coeff.product hU ha k i) (fun k => hb k i) (hi i (Finset.mem_insert_self ..))
    refine ⟨V*U,Coeff.product hV hU,?_⟩
    intro j hj
    change (V.val * U.val * A).col j = _
    rw [Matrix.mul_assoc]
    change V.val *ᵥ X.col j = B.col j
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hm
    · have hx : X.col j = B.col j := he j hj
      refine (hf _ ?_).trans hx
      exact (hi j (Finset.mem_insert_of_mem hj)).trans (by rw [hx])

theorem align {ι : Type} [Fintype ι] {A B : Matrix (Fin d) ι ℂ}
    (ha : ∀ i j, F.admits (A i j)) (hb : ∀ i j, F.admits (B i j))
    (h : Aᴴ*A = Bᴴ*B) :
    ∃ U : unitary (Square d), (∀ i j, F.admits (U.val i j)) ∧ U.val*A = B := by
  obtain ⟨U,hU,hm⟩ := match_on ha hb Finset.univ (by intros; rw [h])
  exact ⟨U,hU,Matrix.ext fun i j => congrFun (hm j (Finset.mem_univ _)) i⟩

end BoundaryDomains.Alignment
