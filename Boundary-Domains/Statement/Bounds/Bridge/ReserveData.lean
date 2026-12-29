import Statement.Bounds.Bridge.LocalEdges

/-! # Parameters and labelled point tables for the length problem -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

def height (Φ : ℝ) := min 1 (Φ^2-1) / 2

def width (Φ : ℝ) := ⌈1 / height Φ⌉₊ + 1

abbrev Label (p : ℕ) := Bool × Fin p

def within (p : ℕ) (h : ℝ) (i j : Label p) : ℝ :=
  if i.1 = j.1 then
    if i.2 = j.2 then 0 else 1 + 1 / (2 * ((p : ℝ) - 1))
  else 1 - 2 * reserve p + h

def between (h t : ℝ) (i j : Bool) : ℝ :=
  1 + h / 2 * (1 - sign i * sign j * t)

def targetGram (x : V → Space n) (u v : V) : ℝ := ⟪x u,x v⟫_ℝ

def readError (h : ℝ) (ε : V → V → ℝ) : V → V → ℝ := fun u v => 12 * ε u v / h

def fits (G : Test V s Δ) (M ε : V → V → ℝ) (h : ℝ) (Y : V → Label p → Space m) : Prop :=
  (∀ v i j, ‖Y v i - Y v j‖^2 = within p h i j) ∧
  ∀ u v, v ∈ G.adj u → ∀ i j,
    between h (M u v) i.1 j.1 ≤ ‖Y u i - Y v j‖^2 ∧
    ‖Y u i - Y v j‖^2 ≤ (1+ε u v)^2 * between h (M u v) i.1 j.1

def distances (G : Test V s Δ) (M ε : V → V → ℝ) (p : ℕ) (h : ℝ) : Set ℕ :=
  {m | ∃ Y : V → Label p → Space m, fits G M ε h Y}

def innerOrders (G : Test V s Δ) (M δ : V → V → ℝ) : Set ℕ :=
  gramOrders (fun u v => v ∈ G.adj u) M δ

def center (Y : Label p → Space m) (i : Bool) : Space m :=
  (p:ℝ)⁻¹ • ∑ a : Fin p, Y (i,a)

def decoded (h : ℝ) (Y : Label p → Space m) : Space m :=
  (Real.sqrt h)⁻¹ • (center Y false - center Y true)

def meanDist (X Y : Label p → Space m) (i j : Bool) : ℝ :=
  (∑ a : Fin p, ∑ b : Fin p, ‖X (i,a) - Y (j,b)‖^2) / (p:ℝ)^2

end BoundaryDomains.Bounds.Bridge
