import Statement.Bounds.LocalMaps.MapData
import Statement.Bounds.Geometry.WorstData

/-! # Edge labels and the centered input used for the two dimension estimates -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}
variable [Fintype V] {d s : ℕ} {Φ ε η : ℝ} {G : Worst.Test V s Δ}
  {X : V → Block ℝ d 1}

def labelPairs (G : Worst.Test V s Δ) :=
  univ.filter fun e : V × V => e.2 ∈ G.adj e.1

abbrev Edge (G : Worst.Test V s Δ) := ↥(labelPairs G)

def translate (X : V → Block ℝ d 1) (i : V) :=
  X i - (Fintype.card V : ℝ)⁻¹ • ∑ j, X j

def augment (a : ℝ) (y : Block ℝ d 1) : Block ℝ (d+1) 1 :=
  Matrix.of (Fin.cons (fun _ => a) y)

def lifted (X : V → Block ℝ d 1) (i : V) :=
  augment (Real.sqrt (1/(2*Fintype.card V))) (translate X i)

def closeHeight (Δ : ℕ) (Φ ε : ℝ) :=
  ⌈((Δ:ℝ)+1)*(2+12*(Φ^2-1)/ε)⌉₊

def sampleHeight (Δ : ℕ) (Φ ε : ℝ) :=
  ⌈144000*Φ^2*Real.log (2*(Δ:ℝ))/ε^2⌉₊

end BoundaryDomains.Bounds.Local
