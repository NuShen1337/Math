import Statement.Inverse.Compiler.MarkData
import Statement.Inverse.Estimates.WeightData
import Statement.Foundations.Reader.CliqueData

/-! # Correcting each physical clique once -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

structure Repaired {I : Type} [Fintype I] (z : ℝ) (P Q : Table I d) : Prop where
  clique : Clique Q
  full : (∑ i, Q i) = 1
  close : ∀ a : Allowance, Covers a d z (d - totalRank P) → ∀ i, Near a 21 (Q i) (P i)

structure Choices (R K : Type) (d : ℕ) where
  base : K → Table Axis d
  extra : R → Extra → Table Reader.Slot d

structure Repairs (D : Layout R K) (P : Table (Site R K) d) (z : ℝ)
    (Q : Choices R K d) : Prop where
  base : ∀ k, Repaired z (P ∘ rail k) (Q.base k)
  extra : ∀ r q, Repaired z (P ∘ D.label (.inr (r,q))) (Q.extra r q)

def Choices.panel (Q : Choices R K d) (D : Layout R K) (r : R) (s : Reader.Prompt) :
    Table Reader.Slot d :=
  if h : s = .r₁ then Q.base (D.host r) ∘ (D.pair r).place else Q.extra r ⟨s,h⟩

def markLost (D : Layout R K) (P : Table (Site R K) d) (b : Mark R K) :=
  d - totalRank (P ∘ D.label b)

def Charged (D : Layout R K) (P : Table (Site R K) d) (z : ℝ) (a : Allowance)
    (b : Mark R K) : Prop := Covers a d z (markLost D P b)

structure ReaderCost (D : Layout R K) (P : Table (Site R K) d) (z : ℝ) (a : Allowance)
    (r : R) : Prop where
  base : Charged D P z a (.inl (D.host r))
  extra : ∀ q, Charged D P z a (.inr (r,q))

end BoundaryDomains.Compiler
