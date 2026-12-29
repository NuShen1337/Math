import Statement.Inverse.Processor.ProcessorData

/-! # The deterministic execution beginning at a single free choice -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

variable [Algebra ℂ R]

def walk (f : ℕ → Op V) (s : ℕ) (g : Core → R) : ℕ → Cell V → R
  | 0 => (f s).load g
  | t+1 => fun i => value (walk f s g t) ((f (s+t)).change i)

def computed (f : ℕ → Op V) (s : ℕ) (g : Core → R) (t : ℕ) :=
  value (walk f s g t) (f (s+t)).test

def earned (f : ℕ → Op V) (s : ℕ) (g : Core → R) (t : ℕ) :=
  value (walk f s g t) (f (s+t)).amount

def evidence (f : ℕ → Op V) (s : ℕ) (g : Core → R) (t : ℕ) : Bus V → R
  | none => value (walk f s g t) (f (s+t)).give
  | some i => walk f s g t i

def Costs (D : Scale R) (f : ℕ → Op V) (x : ℝ) (Z : ℕ → Bus V → R) : Prop :=
  ∀ t j, D.rk (value (combine (Z t) (Z (t+1))) (rules (f t) j)) ≤ growth t*x

structure Segment (f : ℕ → Op V) (s l : ℕ) : Prop where
  starts : (f s).begins=true
  rest : ∀ j, 0 < j → j ≤ l → (f (s+j)).begins=false
  live : ∀ j, j < l → (f (s+j)).ends=false
  last : (f (s+l)).ends=true

def Tallies (f : ℕ → Op V) (k : ℕ) : Prop :=
  8 ≤ k ∧ ∀ t, expense (f t).test < k ∧ expense (f t).give < k ∧
    ∀ i, expense ((f t).change i) < k

end BoundaryDomains.Controller
