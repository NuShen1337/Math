import Statement.Foundations.Oracle.OracleData
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Prefix payments and the proposed residual from a bit mask -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

def chosen (W : ℕ → ℝ) (B : ℕ → Prop) (i : ℕ) : ℝ := if B i then W i else 0

def segment (W : ℕ → ℝ) (B : ℕ → Prop) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, chosen W B i

def residue (W : ℕ → ℝ) (x : ℝ) (m i : ℕ) : ℝ :=
  x - segment W (fun j => m.testBit j) i

def check (W : ℕ → ℝ) (x : ℝ) (m i : ℕ) : Prop :=
  (m.testBit i ∧ W i + W i < residue W x m i + residue W x m i + residue W x m i) ∨
    (¬ m.testBit i ∧ residue W x m i + residue W x m i + residue W x m i < W i + W i)

end BoundaryDomains.Digit
