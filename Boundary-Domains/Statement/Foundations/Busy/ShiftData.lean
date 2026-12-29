import Statement.Foundations.Busy.BusyFamilyData
import Statement.Foundations.FiniteTest.OrderQuery

/-! # Programs which test their own base graph -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def Samples.stopOnFailure (F : Samples) (p : ℕ × ℕ) : Prop :=
  Finishes p.1.unpair.2 p.2 ∧ ∀ d ≤ p.2, ¬F.test p.1 d

def Samples.strictTarget (F : Samples) (p : ℕ × ℕ) : Prop :=
  FiniteTest.query (F.core p.1.unpair.2,p.2,0,8*(F.m p.1.unpair.2:ℚ))

def Samples.overhead (F : Samples) (c e : ℕ) :=
  max (length (Nat.pair c e)) (F.N (Nat.pair c e))

def searchLength (c e : ℕ) := length (Nat.pair c e)

end BoundaryDomains.Effective
