import Statement.Foundations.FiniteTestRational.ArrayCheck

/-! # Input fractions and output arrays for rational window search -/

noncomputable section
namespace BoundaryDomains.Effective

open FiniteTest
open scoped Classical

abbrev RationalWindow := Graph × ℕ × ℕ × ℚ

abbrev MarginAnswer := ℕ × ℚ × Container

def marginTest (x : RationalWindow × MarginAnswer) : Prop :=
  0 < x.2.1 ∧ 0 < x.2.2.2.1 ∧ x.1.2.2.2 < x.2.2.1 ∧
    inspect true ((x.1.1,x.2.1,x.1.2.1,x.1.2.2.1,x.2.2.1),x.2.2.2)

def marginTable (T : Graph) (a : MarginAnswer) : Table (Fin T.n) a.1 :=
  rationalTable a.2.2.1 (arrayAt T.n a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)

end BoundaryDomains.Effective
