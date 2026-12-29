import Statement.Bounds.EdgeCapacity.ReadingData
import Theoretical.Bounds.ColumnPlacement.CutMask
import Theoretical.Bounds.LocalRing.PrimeBase

/-! # Coordinate projections are rational and belong to every localization -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem coordinate_iff (P : Square d) : coordinate P ↔
    (∀ i j, i ≠ j → P i j = 0) ∧ (∀ i, P i i = 0 ∨ P i i = 1) := by
  constructor
  · rintro ⟨T,rfl⟩
    constructor
    · intro i j h;simp [mask,h]
    · intro i;by_cases hi : i ∈ T <;> simp [mask,hi]
  · rintro ⟨ha,hb⟩
    refine ⟨univ.filter (fun i => P i i=1),?_⟩
    ext i j
    by_cases h : i = j
    · subst j
      rcases hb i with he|he <;> simp [mask,he]
    · simp [mask,h,ha i j h]

theorem coordinate_projection (h : coordinate P) : IsProjection P := by
  obtain ⟨T,rfl⟩ := h
  exact mask_proj _

theorem coordinate_local (p : ℕ) (h : coordinate P) : localized p P := by
  intro i j
  have h0 : P i j = 0 ∨ P i j = 1 := by
    obtain ⟨ha,hb⟩ := (coordinate_iff _).mp h
    by_cases e : i = j
    · subst j;exact hb i
    · exact Or.inl (ha i j e)
  rcases h0 with he|he
  · exact ⟨0,Congruence.local_zero p,by simpa using he⟩
  · exact ⟨1,Congruence.local_one p,by simpa using he⟩

theorem coordinate_mass (h : coordinate P) : mass P = rankValue P := by
  rw [mass,(coordinate_projection h).trace_eq_rank,Complex.natCast_re,rankValue]

theorem rational_entries {A : Block ℂ d s} (h : Entries .rational A) (F : Coeff) :
    Entries F A := by
  intro i j
  obtain ⟨q,hq⟩ := h i j
  rw [hq]
  exact F.rational_scalar q

end BoundaryDomains.Bounds.Capacity
