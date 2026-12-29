import Statement.Inverse.LayerPrice.CarryData

/-! # A rational diagonal with an integral total has an exact cyclic carry -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {w : ℚ}

theorem fraction_bounds (w : ℚ) (i : Fin k) : 0 ≤ fraction w i ∧ fraction w i ≤ 1 :=
  ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem drop_bit (w : ℚ) (i : Fin k) : dropBit w i=0 ∨ dropBit w i=1 := by
  unfold dropBit
  split <;> simp

theorem fraction_next [NeZero k] (h : ∃ m : ℕ, (k:ℚ)*w=m) (i : Fin k) :
    fraction w (i+1)=Int.fract (fraction w i + w) := by
  obtain _ | k := k
  · exact Fin.elim0 i
  rw [fraction,fraction,Int.fract_fract_add,Fin.val_add_one]
  split
  · rename_i hi
    subst i
    have hi := Fin.val_last k
    obtain ⟨m,hm⟩ := h
    rw [show ((Fin.last k).val:ℚ)*w+w=(m:ℚ) by rw [← hm,hi]; push_cast; ring]
    simp
  · push_cast
    ring_nf

theorem carry_step [NeZero k] (h : ∃ m : ℕ, (k:ℚ)*w=m)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (i : Fin k) :
    w-dropBit w i=fraction w (i+1)-fraction w i := by
  rw [fraction_next h,dropBit]
  have ht : fraction w i < 1 := Int.fract_lt_one _
  have hp := (fraction_bounds w i).1
  split
  · rename_i he
    rw [← Int.fract_sub_one,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    ring
  · rename_i he
    rw [Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    ring

end BoundaryDomains.Controller
