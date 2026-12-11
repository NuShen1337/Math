import Theoretical.Quantum.CoherentModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle.QuantumQuery.GateCircuit

abbrev Bits (n : Nat) := Fin n → Bool
abbrev State (n : Nat) := EuclideanSpace ℂ (Bits n)

/-- Each symbol of a fixed gate alphabet has a local arity and acts by a
complex-linear isometry on precisely those wires. -/
structure Library (G : Type) where
  arity : G → Nat
  action : (g : G) → State (arity g) →ₗᵢ[ℂ] State (arity g)

/-- The selected wires, in gate order, are the initial wires of the
specified permutation. The remaining wires form the spectator register. -/
structure Call {G : Type} (library : Library G) (n : Nat) where
  gate : G
  order : Equiv.Perm (Fin n)
  fits : library.arity gate ≤ n

def wirePermutation {n : Nat} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun x := x ∘ p
  invFun x := x ∘ p.symm
  left_inv x := by funext i; exact congrArg x (p.apply_symm_apply i)
  right_inv x := by funext i; exact congrArg x (p.symm_apply_apply i)

/-- Partition the permuted wires into the target register and its complement. -/
def wireLayout {n k : Nat} (fits : k ≤ n) (p : Equiv.Perm (Fin n)) :
    Bits n ≃ Bits k × Bits (n - k) :=
  (wirePermutation p).trans
    ((Equiv.arrowCongr (finCongr (show n = k + (n - k) by omega)) (Equiv.refl Bool)).trans
      (Fin.appendEquiv k (n - k)).symm)

def slice {B W : Type} (x : EuclideanSpace ℂ (B × W)) (w : W) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun b => x (b, w)

/-- Apply the same local gate to each spectator value. This acts on the
entire state, including superposed and entangled spectator registers. -/
def blockAction {B W : Type} [Fintype B] (f : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (x : EuclideanSpace ℂ (B × W)) : EuclideanSpace ℂ (B × W) :=
  WithLp.toLp 2 fun bw => f (slice x bw.2) bw.1

def Call.eval {G : Type} {library : Library G} {n : Nat} (call : Call library n)
    (x : State n) : State n :=
  let layout := wireLayout call.fits call.order
  basisRelabel layout.symm (blockAction (library.action call.gate) (basisRelabel layout x))

/-- Gates are applied in their list order, with no restrictions on the
initial state. -/
def eval {G : Type} {library : Library G} {n : Nat} (gates : List (Call library n))
    (x : State n) : State n :=
  gates.foldl (fun state gate => gate.eval state) x

end NPOracle.QuantumQuery.GateCircuit
