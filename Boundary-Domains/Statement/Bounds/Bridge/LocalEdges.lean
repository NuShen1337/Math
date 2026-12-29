import Statement.Bounds.Geometry.WorstData
import Statement.Bounds.Anchors.AnchorData

/-! # Oriented soft edges and the local budget for a length correction -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

def soft (G : Test V s Δ) (v : V) : Finset V :=
  (G.adj v).filter fun w => G.fixed v w = false

def deltaOK (G : Test V s Δ) (δ : V → V → ℝ) : Prop :=
  ∀ u v, v ∈ G.adj u → 0 ≤ δ u v ∧ δ u v = δ v u ∧ (G.fixed u v = true → δ u v = 0)

def reserve (p : ℕ) : ℝ := 1 / (4 * (p : ℝ))

def budget (G : Test V s Δ) (δ ε : V → V → ℝ) (h : ℝ) (p : ℕ) : Prop :=
  (∀ u v, v ∈ G.adj u → h * δ u v ≤ 2 * ε u v) ∧
  ∀ u, (∑ v ∈ soft G u, h * δ u v / 4) ≤ reserve p / 2

def factor (p r : ℕ) (h : ℝ) : ℝ :=
  min 1 (2 * reserve p / (h * max 1 (r : ℝ)))

variable [Fintype V]

def edges (G : Test V s Δ) : Finset (V × V) :=
  univ.filter fun e => e.2 ∈ soft G e.1 ∧ Fintype.equivFin V e.1 < Fintype.equivFin V e.2

def incident (G : Test V s Δ) (v : V) : Finset ↥(edges G) :=
  univ.filter fun e => e.val.1 = v ∨ e.val.2 = v

def other (e : ↥(edges G)) (v : V) : V :=
  if e.val.1 = v then e.val.2 else e.val.1

def peers (G : Test V s Δ) (e : ↥(edges G)) : Finset ↥(edges G) :=
  (insert e.val.1 (G.adj e.val.1) ∪ insert e.val.2 (G.adj e.val.2)).biUnion (incident G)

def amp (δ : V → V → ℝ) (h : ℝ) (v : V) (e : ↥(edges G)) : ℝ :=
  let a := Real.sqrt (h * δ e.val.1 e.val.2 / 4)
  if e.val.1 = v then a else -a

def tag (G : Test V s Δ) (δ : V → V → ℝ) (h : ℝ) (c : ↥(edges G) → Fin q) (v : V) :
    Space q :=
  WithLp.toLp 2 fun i => ∑ e ∈ incident G v, if c e = i then amp δ h v e else 0

def separates (G : Test V s Δ) (c : ↥(edges G) → Fin q) : Prop :=
  ∀ u v, u = v ∨ v ∈ G.adj u → ∀ e ∈ incident G u, ∀ f ∈ incident G v, c e = c f → e = f

end BoundaryDomains.Bounds.Bridge
