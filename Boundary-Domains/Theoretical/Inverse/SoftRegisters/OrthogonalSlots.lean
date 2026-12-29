import Theoretical.Inverse.SoftRegisters.ColumnPack
import Theoretical.Inverse.SoftRegisters.PositionCodes

/-! # Placing reflections and two-block isometries on disjoint slots -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem combine_slots (G : Game n q) (A : Fin n → Square d) (X Y : G.cross → Square d)
    (ha : ∀ i, A i ∈ unitary (Square d)) (hf : ∀ i, Entries F (A i))
    (hx : ∀ a, (X a)ᴴ * X a + (Y a)ᴴ * Y a = 1)
    (hX : ∀ a, Entries F (X a)) (hY : ∀ a, Entries F (Y a)) :
    ∃ V : Square (d*G.len), V ∈ unitary (Square (d*G.len)) ∧ Entries F V ∧
      (∀ i, V * slot d (G.label i) = slot d (G.label i)*A i) ∧
      ∀ a, V * slot d (G.check a) = slot d (G.check a)*X a + slot d (G.pad a)*Y a := by
  let f : Fin n ⊕ G.cross → Block ℂ (d*G.len) d :=
    Sum.elim (fun i => slot d (G.label i)) (fun a => slot d (G.check a))
  let g : Fin n ⊕ G.cross → Block ℂ (d*G.len) d :=
    Sum.elim (fun i => slot d (G.label i)*A i)
      (fun a => slot d (G.check a)*X a + slot d (G.pad a)*Y a)
  have hf' : ∀ i, Entries F (f i) := by
    rintro (i|a) <;> exact slot_field _ _ _
  have hg : ∀ i, Entries F (g i) := by
    rintro (i|a)
    · exact Entries.mul (slot_field _ _ _) (hf i)
    · exact Entries.add (Entries.mul (slot_field _ _ _) (hX a))
        (Entries.mul (slot_field _ _ _) (hY a))
  have he : ∀ i j, (f i)ᴴ*f j = (g i)ᴴ*g j := by
    rintro (i|a) (j|b) <;> simp only [f,g,Sum.elim_inl,Sum.elim_inr,slot_ortho]
    · rw [slot_product]
      by_cases hij : i=j
      · subst j
        simp only [↓reduceIte]
        exact (ha i).1.symm
      · simp only [ite_eq_right (G.label_inj.ne hij)]
    · rw [Matrix.mul_add,slot_product,slot_product]
      simp only [ite_eq_right (Game.label_check i b),ite_eq_right (Game.label_pad i b),add_zero]
    · rw [conjTranspose_add,Matrix.add_mul,slot_product,slot_product]
      simp only [ite_eq_right (Game.label_check j a).symm,ite_eq_right (Game.label_pad j a).symm,
        add_zero]
    · rw [pair_product _ _ _ _ _ _ _ _ (Game.check_pad _ _) (Game.check_pad _ _).symm]
      by_cases hab : a=b
      · subst b
        simp only [↓reduceIte,hx]
      · simp only [ite_eq_right (G.check_inj.ne hab),ite_eq_right (G.pad_inj.ne hab),add_zero]
  obtain ⟨V,hV,hfV,h⟩ := align_blocks f g hf' hg he
  exact ⟨V,hV,hfV,fun i => h (.inl i),fun a => h (.inr a)⟩

end BoundaryDomains.Payment
