import Theoretical.Inverse.ImaginaryTrace.CropUnitary

/-! # The same orientation includes all input symbols and both averaging witnesses -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix RankRing Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} {m d n : ℕ} {J P U X : Square d} {A B : Block ℂ d m}

theorem cropped_table (j : ι) {T : Table ι d} (ht : Feasible .complex T) :
    ∃ (r : ℕ) (V : Block ℂ d r) (z : ℂ) (Y : Table ι r),
      r ≤ d ∧ d ≤ 2*r ∧ Vᴴ*V = 1 ∧ (z = Complex.I ∨ z = -Complex.I) ∧
      Feasible .complex Y ∧ Y j = z • (1 : Square r) ∧
      ∀ i, (T i*V-V*Y i).rank ≤ cornerCost j T i := by
  obtain ⟨r,V,z,hr,hb,hV,hz,hJ,h⟩ := sign_isometry (ht j).1
  choose W hw hh using fun i => cropped_unitary hV (ht i).1 (h (T i))
  let Y : Table ι r := fun i => if i = j then z • (1 : Square r) else W i
  refine ⟨r,V,z,Y,hr,hb,hV,hz,?_,by simp [Y],?_⟩
  · intro i
    refine ⟨?_,fun _ _ => trivial⟩
    dsimp only [Y]
    split
    · exact phase_unitary r hz
    · exact hw i
  · intro i
    dsimp only [Y]
    split
    · subst i
      unfold cornerCost signDefect
      omega
    · exact hh i

end BoundaryDomains.Moment
