import Statement.Foundations.Padded.PaddedModel
import Statement.Foundations.EffectiveGraphs.GraphCombinators
import Statement.Foundations.Busy.StepData

/-! # Uniform graph families and their two padded branches -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Saturation

/-- Data printed on input e. The instruction that computes it need not wait
for e to halt. -/
structure Samples where
  table : ℕ → Graph
  m : ℕ → ℕ

structure Uniform (F : Samples) : Prop where
  graph : Run Zero F.table
  count : Run Zero F.m

structure Separated (F : Samples) : Prop extends Uniform F where
  witness : ∀ e, Constant (F.table e).G (F.m e) (Halt e)

def Samples.N (F : Samples) (e : ℕ) : ℕ := baseSize (F.table e).G (F.m e)

def Samples.core (F : Samples) (e : ℕ) : Graph :=
  ((F.table e).copies 8).join (Graph.empty (8*F.m e-3))

def Samples.pad (F : Samples) (e n : ℕ) : Graph :=
  (F.core e).join (Graph.clique (n-F.N e))

def Samples.bound (F : Samples) (e : ℕ) : ℚ :=
  if Halt e then 8 * (F.m e:ℚ) else 8 * (F.m e:ℚ) - 3

def radius (n : ℕ) : ℚ := 1/(4 * (n:ℚ))

def Samples.test (F : Samples) (e d : ℕ) : Prop :=
  0 < d ∧ 8*(F.m e:ℝ)-2 ≤ (F.core e).S d (radius (F.N e))

end BoundaryDomains.Effective
