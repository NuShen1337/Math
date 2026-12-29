import Statement.Foundations.Busy.ProgramGraphs

/-! # Dimension minima and the maximum over all eligible program strings -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

inductive Aim where
  | near | hit

def Aim.z (b : Aim) (n : ℕ) : ℚ := match b with
  | .near => radius n
  | .hit => 0

def Aim.slack (b : Aim) : ℚ := match b with
  | .near => 1
  | .hit => 0

def succeeds (b : Aim) (T : Graph) (d : ℕ) : Prop :=
  0 < d ∧ T.A - (b.slack:ℝ) ≤ T.S d (b.z T.n)

def firstOrder (b : Aim) (T : Graph) := sInf {d : ℕ | succeeds b T d}

def Samples.member (F : Samples) (n : ℕ) (T : Graph) : Prop :=
  ∃ e, length e ≤ n ∧ F.N e ≤ n ∧ Nonempty (T.G ≃g (F.pad e n).G)

def Samples.entry (F : Samples) (b : Aim) (e n : ℕ) :=
  if F.N e ≤ n then firstOrder b (F.pad e n) else 1

def Samples.D (F : Samples) (b : Aim) (n : ℕ) :=
  max 1 ((Finset.range (2^n)).sup fun e => F.entry b e n)

def SameDegree (X Y : Oracle) : Prop := Run X Y ∧ Run Y X

def Dominates (f : ℕ → ℕ) : Prop :=
  ∀ u : ℕ → ℕ, Run Zero u → ∃ n, ∀ k ≥ n, u k < f k

end BoundaryDomains.Effective
