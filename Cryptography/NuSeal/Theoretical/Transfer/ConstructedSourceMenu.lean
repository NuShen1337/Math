import Theoretical.Source.SupportConstructedMap
import Theoretical.Source.SeededSourceMapCompatibility
import Theoretical.Primitives.Interfaces.EncodedOriginalNativeRoles

/-! The constructed support-to-source NAND map fills every source-menu entry.
Native OT dimensions and gate polynomials supply all family resources. No
reduction circuit, correctness assertion or reduction budget is a premise. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.ConstructedSourceMenu
open NandArithmetic EncodedOracleDAG EncodedOTSupportMenu WrapperResources
open Exploration Exploration.SeededSourceMapCompatibility

/-- Identical matrix-bit interpretation on the physical NAND output. -/
theorem mappedMatrix_eq {k N : Nat} (c : Circuit (k+1) (matrixWidth N)) (input : Bits (k+1)) :
    mappedMatrix c input = SupportConstructedMap.evaluatedMatrix k N c input := rfl

/-- The actual circuit constructor specializes to every polynomially bounded
public first-message family, with all arities supported. -/
theorem bounded_base_family (r k cap : Nat → Nat)
    (f : ∀ lam,GarblingCircuit.Bounded (1+r lam) (k lam) (cap lam))
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k) (hcap : PolynomiallyBounded cap) :
    ∃ (N : Nat → Nat) (base : ∀ lam,Circuit (k lam+1) (matrixWidth (N lam))),
      (∀ lam,SourcePromise.LegalIndex (N lam)) ∧ PolynomiallyBounded N ∧
      PolynomiallyBounded (fun lam=>(base lam).gates) ∧
      (∀ lam,ConstantSeededMenu.MapComplete (f lam) (base lam)) ∧
      (∀ lam,ConstantSeededMenu.MapSound (f lam) (base lam)) := by
  obtain ⟨C,d,A,j,h⟩ := SupportConstructedMap.exists_base_source_interface
  choose N base hlegal hindex hgates hyes hno using
    (fun lam=>h (r lam) (k lam) (f lam).val)
  have hf : PolynomiallyBounded (fun lam=>(f lam).val.gates) :=
    polynomiallyBounded_of_le hcap (fun lam=>(f lam).property)
  have hsize := circuit_size_polynomial r k (fun lam=>(f lam).val) hr hk hf
  refine ⟨N,base,hlegal,polynomiallyBounded_of_le
    (power_cost_polynomial _ hsize C d) hindex,
    polynomiallyBounded_of_le (power_cost_polynomial _ hsize A j) hgates,?_,?_⟩
  · intro lam key hkey
    rw [mappedMatrix_eq]
    exact hyes lam key false ((member_iff_eval (f lam) key).mp hkey)
  · intro lam key hkey
    rw [mappedMatrix_eq]
    exact hno lam key false (fun hh=>hkey ((member_iff_eval (f lam) key).mpr hh))

/-- Every menu coordinate uses the actual padded source circuit. Parameters
are selected before lambda and before the menu exponent D. -/
theorem bounded_all_menu_interfaces (r k cap : Nat → Nat)
    (f : ∀ lam,GarblingCircuit.Bounded (1+r lam) (k lam) (cap lam))
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k) (hcap : PolynomiallyBounded cap) :
    ∃ C d A j,16≤C ∧ 1≤d ∧ ∀ D,
      ∃ reduce : ∀ lam (i : Fin (actualCount C d D lam)),
        Circuit (k lam+1) (actualInputWidth C d D lam i),
        (∀ lam i,ConstantSeededMenu.MapComplete (f lam) (reduce lam i)) ∧
        (∀ lam i,ConstantSeededMenu.MapSound (f lam) (reduce lam i)) ∧
        (∀ lam i,(reduce lam i).gates≤A*(actualSize C d D lam i+1)^0*(lam+1)^j) := by
  obtain ⟨N,base,hlegal,hindex,hgates,hyes,hno⟩ := bounded_base_family r k cap f hr hk hcap
  exact SeededSourceMapMenu.exists_menu_family r k cap N f base hlegal hindex hgates hyes hno

/-- Native OT algorithms carry the precise dimension and first-gate bounds.
No sender or receiver security assumption is needed to construct this menu. -/
theorem native_all_menu_interfaces (ot : EncodedOriginalNativeRoles.OTFamily) :
    ∃ C d A j,16≤C ∧ 1≤d ∧ ∀ D,
      ∃ reduce : ∀ lam (i : Fin (actualCount C d D lam)),
        Circuit (ot.keyWidth lam+1) (actualInputWidth C d D lam i),
        (∀ lam i,ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i)) ∧
        (∀ lam i,ConstantSeededMenu.MapSound (ot.image lam).firstCircuit (reduce lam i)) ∧
        (∀ lam i,(reduce lam i).gates≤A*(actualSize C d D lam i+1)^0*(lam+1)^j) :=
  bounded_all_menu_interfaces ot.receiverTape ot.keyWidth
    (fun lam=>(ot.programs lam).firstCircuit.gates) (fun lam=>(ot.image lam).firstCircuit)
    ot.receiverTape_poly ot.keyWidth_poly ot.firstGates_poly

end NuSeal.ConstructedSourceMenu
#print axioms NuSeal.ConstructedSourceMenu.native_all_menu_interfaces
