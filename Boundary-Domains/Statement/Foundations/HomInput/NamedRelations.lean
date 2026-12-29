import Statement.Foundations.Attained.OddTarget
import Statement.Foundations.EffectiveGraphs.GraphCombinators

/-! # Row-major finite relations and ordinary projection assignments -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

def assignment [Fintype W] (R : V → V → Prop) (S : W → W → Prop) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ P : V → W → Square d,
    (∀ x a, IsProjection (P x a)) ∧ (∀ x, ∑ a, P x a = 1) ∧
    ∀ x y, R x y → ∀ a b, ¬S a b → P x a * P y b = 0

def entry (k i j : ℕ) : Prop := k.unpair.2.testBit (i*k.unpair.1+j) = true

def relation (k : ℕ) (i j : Fin k.unpair.1) : Prop := entry k i.val j.val

def diagonal (k : ℕ) : Prop := ∃ i < k.unpair.1, entry k i i

def symmetricPart (k : ℕ) : Graph where
  n := k.unpair.1
  G :=
    { Adj i j := i ≠ j ∧ (relation k i j ∨ relation k j i)
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }

def decode (n k : ℕ) : Graph :=
  if diagonal k then Graph.clique (n+1) else symmetricPart k

end BoundaryDomains.HomInput
