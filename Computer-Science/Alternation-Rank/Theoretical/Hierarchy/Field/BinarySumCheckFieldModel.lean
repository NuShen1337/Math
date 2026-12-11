import Theoretical.Hierarchy.Field.CompiledCoordinateCheckerModel
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.GaloisField

namespace NPOracle.LocalArithmetization.BinarySumCheckField

open scoped Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def target (rounds degree : Nat) : Nat := 4 * rounds * degree + degree + 1

def width (rounds degree : Nat) : Nat := (target rounds degree).size

abbrev Carrier (rounds degree : Nat) := GaloisField 2 (width rounds degree)

noncomputable instance (rounds degree : Nat) : Fintype (Carrier rounds degree) := Fintype.ofFinite _
noncomputable instance (rounds degree : Nat) : DecidableEq (Carrier rounds degree) := Classical.decEq _

theorem width_pos (r D : Nat) : 0 < width r D := by
  apply Nat.size_pos.mpr
  unfold target
  omega

theorem card_carrier (r D : Nat) : Fintype.card (Carrier r D) = 2 ^ width r D := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (width r D) (Nat.ne_of_gt (width_pos r D))

theorem enough_elements (r D : Nat) : target r D < Fintype.card (Carrier r D) := by
  rw [card_carrier]
  exact Nat.lt_size_self _

noncomputable def encoding (r D : Nat) : Carrier r D ≃ (Fin (width r D) → Bool) :=
  Fintype.equivOfCardEq (by simp [card_carrier])

noncomputable def basis (r D : Nat) : Module.Basis (Fin (width r D)) (ZMod 2) (Carrier r D) :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 (Nat.ne_of_gt (width_pos r D)))

noncomputable def elements (r D : Nat) : List (Carrier r D) := Finset.univ.toList

noncomputable def centeredIndex (r D : Nat) : Carrier r D ≃ Fin (Fintype.card (Carrier r D)) :=
  let e := Fintype.equivFin (Carrier r D)
  e.trans (Equiv.swap (e 0) ⟨0, Fintype.card_pos⟩)

noncomputable def nodes (r D : Nat) (j : Fin (D + 1)) : Carrier r D :=
  (centeredIndex r D).symm ⟨j.val + 1, by
    have enough := enough_elements r D
    unfold target at enough
    omega⟩

/-- Reconstruct the prover's message using circuits over a binary field
chosen from the number of rounds and the full degree bound. -/
noncomputable def circuitProver (cs : List Constraint) (r prefixLength : Nat)
    (candidate : CoordinateCircuit.ParityCircuitOracle) :
    List (Carrier r (degreeBound cs)) → (Carrier r (degreeBound cs))[X] :=
  let D := degreeBound cs
  let b := basis r D
  coordinateProver b (nodes r D)
    (CoordinateCircuit.circuitQueryBit (elements r D) (encoding r D)
      (fun i => (b.coord i).toAddMonoidHom) cs candidate) (prefixLength + r)

end NPOracle.LocalArithmetization.BinarySumCheckField
