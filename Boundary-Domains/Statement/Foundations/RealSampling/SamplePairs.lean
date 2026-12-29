import Statement.Foundations.FiniteTest.RealSyntax
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Order.Filter.Germ.Basic

/-! # A real number paired with an eventual sequence of real algebraic numbers -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

abbrev SampleReal := algebraicClosure ℚ ℝ

abbrev SampleGerm := Germ (atTop : Filter ℕ) SampleReal

abbrev SamplePair := ℝ × SampleGerm

def firstValue (S : Subring SamplePair) : S →+* ℝ :=
  (RingHom.fst ℝ SampleGerm).comp S.subtype

def sequenceValue (S : Subring SamplePair) : S →+* SampleGerm :=
  (RingHom.snd ℝ SampleGerm).comp S.subtype

def Approximates (A : SamplePair) : Prop :=
  ∃ f : ℕ → SampleReal, (f : SampleGerm) = A.2 ∧
    Tendsto (fun i => (f i : ℝ)) atTop (𝓝 A.1)

/-- The first projection is injective on the subring. This is the part
that preserves an exact zero, as opposed to a small residual. -/
def FaithfulSamples (S : Subring SamplePair) : Prop :=
  ∀ A ∈ S, Approximates A ∧ (A.1 = 0 → A = 0)

def pairedReal (f : ℕ → SampleReal) (x : ℝ) : SamplePair := (x,(f : SampleGerm))

def sampleConstant : SampleReal →+* SamplePair where
  toFun a := pairedReal (fun _ => a) a
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end BoundaryDomains.FiniteTest
