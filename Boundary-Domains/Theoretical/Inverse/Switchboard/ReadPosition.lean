import Theoretical.Inverse.Switchboard.ScalarsOnSites

/-! # Computing both readings before the shuffles -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem display_read (v w : Fin n → ℚ) (p q : ℕ) :
    reading p q (display v) (display w) =
      display (fun i => readRat p q (v i) (w i)) := by
  have h : (1-stepSize p : ℝ) = ((1-stepRat p : ℚ):ℝ) := by simp [stepSize,stepRat]
  have k : stepSize p = (stepRat p : ℝ) := by simp [stepSize,stepRat]
  rw [reading,h,k,← Complex.coe_smul,← Complex.coe_smul,
    Complex.ofReal_ratCast,Complex.ofReal_ratCast,display_pow,display_pow,
    display_mul,display_mul,display_smul,display_smul,display_add]
  congr 1
  funext i
  rw [readRat,two_mul,pow_add]
  ring

theorem display_next (v w : Fin n → ℚ) (p q : ℕ) :
    nextReading p q (display v) (display w) =
      display (fun i => readRat p q (v i) (w i) - dropRat p (v i)) := by
  have h : 2*stepSize p = ((2*stepRat p : ℚ):ℝ) := by simp [stepSize,stepRat]
  rw [nextReading,display_read,h,← Complex.coe_smul,Complex.ofReal_ratCast,display_pow,
    display_smul,display_sub]
  rfl

theorem Trajectory.controls (a : Trajectory p q) (F : Coeff) (N : ℕ) :
    ∃ U V : Square (8*2^N),
      U ∈ unitary _ ∧ (∀ i j, F.admits (U i j)) ∧
      V ∈ unitary _ ∧ (∀ i j, F.admits (V i j)) ∧
      Clock.reading p q (defect U) (defect V) = display (a.values N) ∧
      nextReading p q (defect U) (defect V) = display (a.nextValues N) := by
  let l := fun i : Fin (2^N) => level N (i.val+1)
  obtain ⟨U,hu,he,hU⟩ := position_defect F (a.r ∘ l)
    (fun i => ⟨(a.site _).1.le,(a.site _).2.1⟩)
  obtain ⟨V,hv,hf,hV⟩ := position_defect F (a.h ∘ l) (fun i => (a.site _).2.2)
  refine ⟨U,V,hu,he,hv,hf,?_⟩
  rw [hU,hV,display_read,display_next]
  constructor
  · exact congrArg display (funext fun i => (a.reading (l i)).symm)
  · apply congrArg display
    funext i
    exact ((a.next (l i)).trans (congrArg (· - dropRat p (a.r (l i))) (a.reading _))).symm

end BoundaryDomains.Clock
