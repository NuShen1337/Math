import Theoretical.Foundations.FiniteTestRational.ProjectionSigns
import Theoretical.Foundations.FiniteTestRational.NormSigns
import Theoretical.Foundations.FiniteTestRational.TraceSigns
import Theoretical.Foundations.FiniteTestRational.BoundedNumerator

/-! # Verification of an explicit rational or Gaussian rational table -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype V] {b p q : ℕ} {t : ℚ} {E : V → V → Prop} {real : Bool}

theorem verified_iff (U : V → IntBlock d) (hd : 0 < d) (hb : 0 < b) (hq : 0 < q) :
    verified real E b p q t U ↔
      Fits (subfield real) E ((p:ℝ)/q) (rationalTable b U) ∧
        (t:ℝ) ≤ score (rationalTable b U) := by
  constructor
  · rintro ⟨hf,he,hs⟩
    have hv (v : V) := (integral_signs real (U v) hb).mp (hf v)
    exact ⟨⟨fun v => (hv v).1,fun v => (hv v).2,fun v w h =>
      (integral_edge (U v) (U w) hb hq).mp (he v w h)⟩,
      (signed_score U hd hb (fun v => (hv v).1) t).mp hs⟩
  · rintro ⟨hf,hs⟩
    exact ⟨fun v => (integral_signs real (U v) hb).mpr ⟨hf.proj v,hf.coeff v⟩,
      fun v w h => (integral_edge (U v) (U w) hb hq).mpr (hf.edge v w h),
      (signed_score U hd hb hf.proj t).mpr hs⟩

theorem verified_box {U : V → IntBlock d} (hb : 0 < b)
    (h : verified real E b p q t U) : Boxed b U :=
  numerators_boxed U hb fun v => ((integral_signs real (U v) hb).mp (h.1 v)).1

end BoundaryDomains.FiniteTest
