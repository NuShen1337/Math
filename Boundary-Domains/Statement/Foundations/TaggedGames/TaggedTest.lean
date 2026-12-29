import Statement.Foundations.GameCoding.GamePrinting

/-! # The two question tags, answer padding and the mass of each question pair -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

def branchWeight {ι : Type} (G : Arena m n) (tag : Fin m → ι) (i j : ι) : ℝ :=
  ∑ x, ∑ y, if tag x = i ∧ tag y = j then (G.weight x y : ℝ) else 0

/-- A super game reads the first question bit before calling either verifier.
Question padding may identify several strings. The decoders are local
left inverses. Only encoded answers enter the branch loss. -/
structure TaggedTest (G : Arena m n) (A : Arena a p) (B : Arena b q) where
  tag : Fin m → Fin a ⊕ Fin b
  first : Fin n → Fin p
  second : Fin n → Fin q
  packFirst : Fin p → Fin n
  packSecond : Fin q → Fin n
  first_inv : Function.LeftInverse first packFirst
  second_inv : Function.LeftInverse second packSecond
  weightFirst : ∀ i j, branchWeight G tag (.inl i) (.inl j) = (A.weight i j : ℝ)/4
  weightSecond : ∀ i j, branchWeight G tag (.inr i) (.inr j) = (B.weight i j : ℝ)/4
  rule : ∀ x y, match tag x, tag y with
    | .inl i, .inl j =>
      (∀ u v, G.bad x y (packFirst u) (packFirst v) = A.bad i j u v) ∧
      ((∃ u v, G.bad x y u v = true) → ∃ a b, A.bad i j a b = true)
    | .inr i, .inr j =>
      (∀ u v, G.bad x y (packSecond u) (packSecond v) = B.bad i j u v) ∧
      ((∃ u v, G.bad x y u v = true) → ∃ a b, B.bad i j a b = true)
    | _, _ => ∀ u v, G.bad x y u v = false

def padAnswer (f : Fin n → Fin p) (j : Fin p → Fin n) (P : Table (Fin p) d) :
    Table (Fin n) d := fun u => if j (f u) = u then P (f u) else 0

def TaggedTest.combine (T : TaggedTest G A B) (M : Strategy a p d) (N : Strategy b q d) :
    Strategy m n d := fun x =>
  match T.tag x with
  | .inl i => padAnswer T.first T.packFirst (M i)
  | .inr j => padAnswer T.second T.packSecond (N j)

def manyCopies (M : Strategy m n d) (k : ℕ) : Strategy m n (d*k) :=
  fun x u => amplify k (M x u)

end BoundaryDomains.Effective
