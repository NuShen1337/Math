import Statement.Foundations.Attained.PatternData

/-! # Encoding any bounded binary relation as a finite mask -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem mask_exists (m n : ℕ) (r : ℕ → ℕ → Prop) : ∃ b, Mask m n r b := by
  let s := (((Finset.range m) ×ˢ (Finset.range n)).filter (fun p => r p.1 p.2)).image
    (fun p => Nat.pair p.1 p.2)
  let b := Finset.equivBitIndices.symm s
  have he : b.bitIndices.toFinset = s := Finset.equivBitIndices.apply_symm_apply s
  refine ⟨b,fun i hi j hj => ?_⟩
  rw [← Nat.mem_bitIndices,← List.mem_toFinset,he,Finset.mem_image]
  constructor
  · rintro ⟨⟨u,v⟩,hu,hp⟩
    have eq := congrArg Nat.unpair hp
    simp only [Nat.unpair_pair,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact (Finset.mem_filter.mp hu).2
  · exact fun h => ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩,h⟩,rfl⟩

end BoundaryDomains.Attained
