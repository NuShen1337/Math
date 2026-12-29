import Theoretical.Inverse.ClockLift.RationalProcedure

/-! # A finite rational search for each clock step -/

noncomputable section
namespace BoundaryDomains.Clock.Lift

open Filter Topology

variable {p q : ℕ} {a b y : ℚ}

theorem rational_selection (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b = 1) (hy : 0 < y) (h1 : y ≤ 1) :
    let u := select p q a b y (search hp hq ha hb hs hy h1)
    0 < u.1 ∧ u.1 ≤ 1 ∧ 0 ≤ u.2 ∧ u.2 ≤ 1 ∧
      y = a*u.1^q+b*u.1^(2*p)*u.2 ∧ (y ≠ 1 → u.1 < 1 ∧ 0 < u.2 ∧ u.2 < 1) :=
  select_spec hb hs _

end BoundaryDomains.Clock.Lift
