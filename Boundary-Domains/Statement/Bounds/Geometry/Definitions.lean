import Statement.Foundations.Experiments.Model

/-! # Frame coordinates, objective functions and port tests -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {K : Type} [RCLike K] {V W : Type*} {m n a b d k : ℕ}
  {r : V → ℕ} {s : W → ℕ} {ι : Type*}

/-- The real pairing also handles complex blocks, without choosing phases. -/
def pair (A B : Block K m n) : ℝ := RCLike.re (Aᴴ * B).trace

/-- Unnormalized squared Frobenius norm. -/
def energy (A : Block K m n) : ℝ := pair A A

/-- A single family in one common ambient space. -/
abbrev Frames (K : Type) (m : ℕ) (r : V → ℕ) := ∀ v, Block K m (r v)

/-- Columns at the same vertex are orthonormal. -/
def Ortho (Y : Frames K m r) : Prop := ∀ v, (Y v)ᴴ * Y v = 1

/-- The edge-dependent left endpoint in the common frame theorem. -/
def radialFloor (m a b : ℕ) : ℝ :=
  max 0 (1 - (max (a : ℝ) b) / (m - min (a : ℝ) b))

def beta (P Q : Block K m m) : ℝ :=
  pair P Q / (Real.sqrt P.rank * Real.sqrt Q.rank)

def seed (i : Fin m × Fin d) : Block K m d := single i.1 i.2 1

/-- Unit covariance on each vertex frame after normalization by the free rank. -/
def direction (P : Block K m m) (X : Block K d a) (i : Fin m × Fin d) : Block K m a :=
  (Real.sqrt P.rank)⁻¹ • (P * seed i * X)

/-- First variation in the parameter s of the rationally normalized frame. -/
def changeBlock (N : Block K a b) (H : Block K m a) (J : Block K m b) : Block K a b :=
  (4 : ℝ) • (Hᴴ * J) - (2 : ℝ) • ((Hᴴ * H)*N) - (2 : ℝ) • (N*(Jᴴ * J))

def weight (H : Block K m a) (s : ℝ) := (1 : Block K a a) + s • (Hᴴ * H)

def raw (A H : Block K m a) (s : ℝ) :=
  A * weight H (-s) + (2 * Real.sqrt s) • H

def move (A H : Block K m a) (s : ℝ) := raw A H s * (weight H s)⁻¹

def variation (N : Block K a b) (H : Block K m a) (J : Block K m b) (s : ℝ) :=
  (weight H s)⁻¹ * changeBlock N H J * (weight J s)⁻¹

abbrev Coefficients (V : Type*) := V × V → ℝ

def Admissible (l θ : Coefficients V) : Prop :=
  ∀ e, l e ≤ θ e ∧ θ e ≤ 1

def cross (Y : Frames K m r) (e : V × V) := (Y e.1)ᴴ * Y e.2

def residual (X : Frames K d r) (Y : Frames K m r) (θ : Coefficients V) (e : V × V) :=
  cross Y e - θ e • cross X e

def loss (T : Finset (V × V)) (X : Frames K d r) (Y : Frames K m r) (θ : Coefficients V) :=
  ∑ e ∈ T, energy (residual X Y θ e)

/-- Sum of the column counts in a chosen closed neighborhood. -/
def load (r : V → ℕ) (S : V → Finset V) (v : V) := ∑ w ∈ S v, r w

/-- The two endpoints of each test include each other in their
neighborhoods. Extra neighbors only weaken the dimensional estimate. -/
def Covers (S : V → Finset V) (T : Finset (V × V)) : Prop :=
  (∀ v, v ∈ S v) ∧ ∀ e ∈ T, e.1 ∈ S e.2 ∧ e.2 ∈ S e.1

/-- Each vertex is obtained by applying its fixed coordinate matrix to the
common frame of its hard component. -/
def anchored (Z : Frames K d s) (g : V → W)
    (L : ∀ v, Block K (s (g v)) (r v)) : Frames K d r :=
  fun v => Z (g v) * L v

/-- Sum over the ordered pairs with the diagonal removed. -/
def off (k : ℕ) : Finset (Fin k × Fin k) := Finset.univ.offDiag

def partners (i : Fin k) := Finset.univ.erase i

/-- An undirected edge is listed once. This is the only graph expansion
hypothesis needed in the following estimates. -/
def Poincare (S : Finset ι) (T : Finset (ι × ι)) (C : ℝ) : Prop :=
  ∀ f : ι → ℝ, ∑ i ∈ S, (f i - (S.card:ℝ)⁻¹ * ∑ j ∈ S, f j)^2 ≤
    C * ∑ e ∈ T, (f e.1 - f e.2)^2

def center (S : Finset ι) (A : ι → Block K m m) : Block K m m :=
  (S.card:ℝ)⁻¹ • ∑ i ∈ S, A i

/-- The full certificate on k clusters of k-1 ports. The degree assumption
is used through the actual count of undirected tests. -/
structure ClusterTests (T : Fin k → Finset (Fin k × Fin k)) (C D : ℝ) : Prop where
  size : 2 ≤ k
  constant : 0 ≤ C
  degree : 0 ≤ D
  endpoints : ∀ i e, e ∈ T i → i ≠ e.1 ∧ i ≠ e.2
  count : ∀ i, 2 * ((T i).card:ℝ) ≤ (k-1:ℝ)*D
  poincare : ∀ i, Poincare (partners i) (T i) C

/-- The lower tests have a simultaneous input in dimension k*r. -/
def standardFrame (K : Type) [RCLike K] (r : ℕ) (i : Fin k) : Block K (k*r) r :=
  Matrix.of fun a b => if finProdFinEquiv (i,b) = a then 1 else 0

end BoundaryDomains.Bounds
