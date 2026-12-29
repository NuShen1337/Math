import Statement.Inverse.CommonKernel.JointLayout
import Theoretical.Inverse.CommonKernel.PathRecursion

/-! # Every reader uses four distinct axes and the reference star covers the frame -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

theorem axis_count [Fintype J] (L : J → Expr V) : 4 ≤ Fintype.card (Location L) := by
  simp only [Location,Fintype.card_sum,Fintype.card_fin,Place,Fintype.card_option]
  omega

theorem slots_injective (r : Wire L) : Function.Injective (slots r) := by
  rcases r with v|(_|(a|(a|t)))
  all_goals
    rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> try exact fun _ => rfl
    all_goals
      simp only [slots,extra,src,dst,anchor,spare,hub,pos,↓reduceIte,Bool.false_eq_true,
        Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
      first | exact fun h => (ends_ne _ h).elim |
        exact fun h => (ends_ne _ h.symm).elim | decide

theorem frame_exists (L : J → Expr V) :
    ∃ f : Chassis L, (∀ r, f.src r = src r) ∧ ∀ r, f.tgt r = dst r := by
  have hc : ∀ i : Location L, i ≠ anchor L → ∃ r : Wire L, src r = anchor L ∧ dst r = i := by
    rintro (i|a) hi
    · fin_cases i
      · exact (hi rfl).elim
      · exact ⟨primary L none,rfl,rfl⟩
      · exact ⟨dead L,rfl,rfl⟩
    · exact ⟨front a,rfl,rfl⟩
  let f : Chassis L := ⟨anchor L,fun r => ⟨slots r,slots_injective r⟩,hc⟩
  exact ⟨f,fun _ => rfl,fun _ => rfl⟩

end BoundaryDomains.Common
