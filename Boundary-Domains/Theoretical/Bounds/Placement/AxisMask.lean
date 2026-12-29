import Theoretical.Bounds.Placement.EntryMask
import Theoretical.Bounds.EdgeCapacity.CompressionGram
import Theoretical.Bounds.Calibration.CalibrationWrite

/-! # Reading a coordinate or a localized matrix on a standard axis -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem coordinate_axis (e : I × Fin s ≃ Fin d) (a : I) (h : coordinate M) :
    coordinate (tag e a * M * (tag e a)ᴴ) := by
  obtain ⟨ha,hb⟩ := (coordinate_iff _).mp h
  apply (coordinate_iff _).mpr
  constructor
  · intro i j h
    obtain ⟨⟨x,u⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨y,v⟩,rfl⟩ := e.surjective j
    rw [tag_entry]
    split
    · rename_i he
      apply ha
      intro h'
      exact h (congrArg e (Prod.ext (he.1.trans he.2.symm) h'))
    · rfl
  · intro i
    obtain ⟨⟨x,u⟩,rfl⟩ := e.surjective i
    rw [tag_entry]
    split
    · exact hb u
    · exact Or.inl rfl

theorem local_axis (e : I × Fin s ≃ Fin d) (a : I) (h : localized p M) :
    localized p (tag e a * M * (tag e a)ᴴ) := by
  intro i j
  obtain ⟨⟨x,u⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨y,v⟩,rfl⟩ := e.surjective j
  rw [tag_entry]
  split
  · exact h u v
  · exact ⟨0,Congruence.local_zero p,by simp⟩

theorem square_column (hr : 0 < r) (A : Block ℂ d s) (M : Square s) :
    restrictTo (r^2) ((r : ℂ) • A) M = A * M * Aᴴ := by
  rw [restrictTo,conjTranspose_smul,star_natCast,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul (r:ℂ) (r:ℂ),← pow_two,Nat.cast_pow,inv_smul_smul₀]
  exact pow_ne_zero _ (by exact_mod_cast hr.ne')

theorem square_flat (hr : 0 < r) (A : Block ℂ d s) :
    flat (r^2) ((r : ℂ) • A) = A*Aᴴ := by
  simpa only [restrictTo,Matrix.mul_one,flat] using square_column hr A 1

theorem first_coordinate (e : I × Fin s ≃ Fin d) (a : I) (hr : 0 < r) :
    coordinate (flat (r^2) ((r : ℂ) • tag e a)) := by
  have h1 : coordinate (1 : Square s) := by
    rw [coordinate_iff]
    exact ⟨fun i j h => by simp [h],fun i => Or.inr (by simp)⟩
  rw [square_flat hr]
  simpa only [Matrix.mul_one] using coordinate_axis e a h1

end BoundaryDomains.Bounds.Capacity
