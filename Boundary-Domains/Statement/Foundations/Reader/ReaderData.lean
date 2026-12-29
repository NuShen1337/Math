import Statement.Foundations.Experiments.Definitions

/-! # The four answers of each question in the axis reader -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}

abbrev Answer := Bool × Bool

abbrev Question (d : ℕ) := Table Answer d

/-- A set bit denotes the negative sign. -/
inductive Cell where
  | fst | snd | pair | odd
  deriving DecidableEq

def position : Cell → Bool → Bool → Answer
  | .fst,s,t => (s,t)
  | .snd,s,t => (t,s)
  | .pair,s,t => (t,s ^^ t)
  | .odd,s,t => (t,!(s ^^ t))

def event (R : Question d) (c : Cell) (s : Bool) :=
  R (position c s false) + R (position c s true)

def sign (R : Question d) (c : Cell) := event R c false - event R c true

def total (R : Question d) := R (false,false) + R (true,false) +
  (R (false,true) + R (true,true))

structure Resolution (K : Square d) (R : Question d) : Prop where
  proj : ∀ i, IsProjection (R i)
  orth : ∀ i j, i ≠ j → R i * R j = 0
  full : total R = K

def Links (R : Question d) (c : Cell) (S : Question d) (e : Cell) : Prop :=
  ∀ s t u, R (position c s t) * S (position e (!s) u) = 0

structure Grid (d : ℕ) where
  r₁ : Question d
  r₂ : Question d
  r₃ : Question d
  c₁ : Question d
  c₂ : Question d
  c₃ : Question d

structure Complete (K : Square d) (g : Grid d) : Prop where
  row₁ : Resolution K g.r₁
  row₂ : Resolution K g.r₂
  row₃ : Resolution K g.r₃
  col₁ : Resolution K g.c₁
  col₂ : Resolution K g.c₂
  col₃ : Resolution K g.c₃
  linkA : Links g.r₁ .fst g.c₁ .fst
  linkB : Links g.r₁ .snd g.c₂ .fst
  linkC : Links g.r₁ .pair g.c₃ .fst
  linkD : Links g.r₂ .fst g.c₁ .snd
  linkE : Links g.r₂ .snd g.c₂ .snd
  linkF : Links g.r₂ .pair g.c₃ .snd
  linkG : Links g.r₃ .fst g.c₁ .pair
  linkH : Links g.r₃ .snd g.c₂ .pair
  linkI : Links g.r₃ .pair g.c₃ .odd

structure AxisMap (P Q U : Square d) : Prop where
  source : Uᴴ * U = P
  target : U * Uᴴ = Q
  right : U * P = U
  left : Q * U = U

def flip (s : Bool) (A : Square d) := if s then -A else A

def graph (P Q U : Square d) (s : Bool) :=
  (2:ℂ)⁻¹ • (P + Q + flip s (U + Uᴴ))

end BoundaryDomains.Reader
