import Statement.Bounds.Geometry.Definitions

/-! # The two worst minimum dimensions

A group label is a set containing the vertex. It is constant on hard edges,
so every hard component is contained in its label. Conversely, taking the
component itself gives such labels for any instance of the paper.
-/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

structure Test (V : Type) (s Δ : ℕ) where
  adj : V → Finset V
  group : V → Finset V
  fixed : V → V → Bool
  loopless : ∀ x, x ∉ adj x
  symmetric : ∀ x y, y ∈ adj x → x ∈ adj y
  fixed_symm : ∀ x y, fixed x y = fixed y x
  degree : ∀ x, (adj x).card ≤ Δ
  member : ∀ x, x ∈ group x
  size : ∀ x, (group x).card ≤ s
  hard : ∀ x y, y ∈ adj x → fixed x y = true → group x = group y

def GramFits (A : Test V s Δ) (X : Frames K d r) (Y : Frames K m r) (ε : ℝ) : Prop :=
  Ortho Y ∧ ∀ u v, v ∈ A.adj u →
    (A.fixed u v = true → cross Y (u,v) = cross X (u,v)) ∧
    ‖cross Y (u,v) - cross X (u,v)‖ ≤ ε

def MetricFits (A : Test V s Δ) (X : V → Block ℝ d 1) (Y : V → Block ℝ m 1) (ε : ℝ) : Prop :=
  ∀ u v, v ∈ A.adj u →
    (A.fixed u v = true → energy (Y u-Y v) = energy (X u-X v)) ∧
    energy (X u-X v) ≤ energy (Y u-Y v) ∧
    energy (Y u-Y v) ≤ (1+ε)^2 * energy (X u-X v)

def Aspect (X : V → Block ℝ d 1) (Φ : ℝ) : Prop :=
  ∀ u v, u ≠ v → 1 ≤ energy (X u-X v) ∧ energy (X u-X v) ≤ Φ^2

def gramCost (A : Test V s Δ) (X : Frames K d r) (ε : ℝ) : ℕ :=
  sInf {m | ∃ Y : Frames K m r, GramFits A X Y ε}

def metricCost (A : Test V s Δ) (X : V → Block ℝ d 1) (ε : ℝ) : ℕ :=
  sInf {m | ∃ Y : V → Block ℝ m 1, MetricFits A X Y ε}

def gramValues (K : Type) [RCLike K] (s Δ n R : ℕ) (ε : ℝ) : Set ℕ :=
  {q | ∃ (V : Type) (h : Fintype V) (A : Test V s Δ) (d : ℕ) (r : V → ℕ)
    (X : Frames K d r), @Fintype.card V h = n ∧ (∀ v, 1 ≤ r v ∧ r v ≤ R) ∧
      Ortho X ∧ gramCost A X ε = q}

def metricValues (s Δ n : ℕ) (Φ ε : ℝ) : Set ℕ :=
  {q | ∃ (V : Type) (h : Fintype V) (A : Test V s Δ) (d : ℕ) (X : V → Block ℝ d 1),
    @Fintype.card V h = n ∧ Aspect X Φ ∧ metricCost A X ε = q}

def worstGram (K : Type) [RCLike K] (s Δ n R : ℕ) (ε : ℝ) : ℕ :=
  sSup (gramValues K s Δ n R ε)

def worstMetric (s Δ n : ℕ) (Φ ε : ℝ) : ℕ :=
  sSup (metricValues s Δ n Φ ε)

def scale (n : ℕ) (ε : ℝ) : ℝ :=
  if ε = 0 then Real.sqrt n else min (Real.sqrt n) (1/ε)

def gramConstant (s Δ : ℕ) : ℝ :=
  (2*Δ + 2:ℝ) + 2*s*(1+s*Δ) + 1

def metricConstant (s Δ : ℕ) (Φ : ℝ) : ℝ :=
  (2*Δ + 2:ℝ) + s*(1+s*Δ)*(1+4*Φ^2) + s*Δ + 2

end BoundaryDomains.Bounds.Worst
