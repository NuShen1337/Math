import Statement.Foundations.Experiments.Definitions
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Nat.Log

/-! # Operations on witnesses and graph conversion hypotheses -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V Y : Type*} [Fintype V] [Fintype Y] {d : ℕ}

/-- A new center is attached to one old vertex and k new leaves. -/
def attachStar (G : SimpleGraph V) (root : V) (k : ℕ) : SimpleGraph (V ⊕ Option (Fin k)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr none => u = root
    | .inr none, .inl u => u = root
    | .inr none, .inr (some _) => True
    | .inr (some _), .inr none => True
    | _, _ => False
  symm.symm := by
    rintro (a|(_|a)) (b|(_|b)) h
    · exact G.adj_symm h
    all_goals exact h
  loopless.irrefl := by
    rintro (a|(_|a))
    · exact G.loopless.irrefl a
    all_goals exact id

/-- The center is zero and every leaf is the identity. -/
def addLeaves (k : ℕ) (P : Table V d) : Table (V ⊕ Option (Fin k)) d
  | .inl v => P v
  | .inr none => 0
  | .inr (some _) => 1

/-- A finite least order, with an actual witness and a universal lower bound. -/
structure Minimum (F : Coeff) (E : V → V → Prop) (z a : ℝ) (d : ℕ) : Prop where
  hit : Reaches F E z a d
  lower : ∀ m, Reaches F E z a m → d ≤ m

/-- Exact endpoint data are separate from positive-window attainment. -/
structure Readings (G : SimpleGraph V) (q r s : ℝ) : Prop where
  arithmetic : strict .rational G.Adj = q
  analytic : strict .complex G.Adj = r
  limiting : soft .complex G.Adj = s

/-- Tail periodicity of an integer sequence. -/
def TailPeriod (f : ℕ → ℕ) (p : ℕ) : Prop := ∃ N, ∀ n ≥ N, f (n+p) = f n

/-- Integer rank shortfall relative to an integer score cap. -/
def deficit (F : Coeff) (E : V → V → Prop) (z : ℝ) (q d : ℕ) :=
  q*d - peakRank F E z d

/-- A compiler contract. Both implications must preserve the physical
order and field. Only the return direction may enlarge the window. -/
structure WindowTransfer (G : SimpleGraph V) (X : SimpleGraph Y) (c B ρ : ℝ) : Prop where
  factor : 0 < B
  radius : 0 < ρ
  build : ∀ {F : Coeff} {d : ℕ} {z τ : ℝ}, 0 ≤ z → z ≤ ρ →
    Reaches F G.Adj z τ d → Reaches F X.Adj z (τ+c) d
  read : ∀ {F : Coeff} {d : ℕ} {z τ : ℝ}, 0 ≤ z → z ≤ ρ →
    Reaches F X.Adj z (τ+c) d → Reaches F G.Adj (B*z) τ d

/-- Positions are one-based. Position one holds the last scalar. -/
def Clock.level (N i : ℕ) := N - Nat.clog 2 i

end BoundaryDomains
