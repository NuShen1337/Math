import Statement.Foundations.Oracle.JumpData
import Statement.Inverse.DiscountCode.BitSeries

/-! # A universal enumeration of the computably enumerable subsets of the naturals -/

namespace BoundaryDomains.Discount

open Effective

def listed (e i : ℕ) : Prop := Halt (Nat.pair e i)

def tagged (n : ℕ) : Prop := interlace (listed n.unpair.1) n.unpair.2

end BoundaryDomains.Discount
