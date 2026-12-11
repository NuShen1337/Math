import Theoretical.Source.SourceMapResourcesMenu
import Theoretical.Transfer.ConstantSeededMenuSource

/-! Every actual menu coordinate from a proved seeded base source family.
The primitive input width remains k. This module only pads and compiles the
already-built base matrix circuit; it does not assume a whole-wrapper budget. -/
namespace NuSeal.Exploration.SeededSourceMapMenu
open NandArithmetic EncodedOTSupportMenu WrapperResources SourceMapResources

theorem lift_complete {r k cap N : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (base : Circuit (k+1) (matrixWidth N)) (M : Nat) (hN : 0<N) (hNM : N≤M)
    (hdvd : N∣M) (h16 : 16∣N) (hc : ConstantSeededMenu.MapComplete f base) :
    ConstantSeededMenu.MapComplete f (liftReduction base M hN hNM hdvd) := by
  intro key hkey
  rw [liftReduction_matrix]
  exact SourcePromise.upwardMatrix_yes N M hN hNM hdvd h16 _ (hc key hkey)

theorem lift_sound {r k cap N : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (base : Circuit (k+1) (matrixWidth N)) (M : Nat) (hN : 0<N) (hNM : N≤M)
    (hdvd : N∣M) (hs : ConstantSeededMenu.MapSound f base) :
    ConstantSeededMenu.MapSound f (liftReduction base M hN hNM hdvd) := by
  intro key hkey
  rw [liftReduction_matrix]
  exact SourcePromise.upwardMatrix_no N M hN hNM hdvd _ (hs key hkey)

theorem menu_complete (C d D lam N : Nat) (hC : 16≤C)
    (hN : SourcePromise.LegalIndex N) (hi : N≤reductionIndexBound C d lam)
    {r k cap : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (base : Circuit (k+1) (matrixWidth N)) (hc : ConstantSeededMenu.MapComplete f base) :
    ∀ i, ConstantSeededMenu.MapComplete f (menuLift C d D lam N hC hN hi base i) := by
  intro i
  apply lift_complete
  · exact SourcePromise.legalIndex_divisible_sixteen N hN
  · exact hc

theorem menu_sound (C d D lam N : Nat) (hC : 16≤C)
    (hN : SourcePromise.LegalIndex N) (hi : N≤reductionIndexBound C d lam)
    {r k cap : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (base : Circuit (k+1) (matrixWidth N)) (hs : ConstantSeededMenu.MapSound f base) :
    ∀ i, ConstantSeededMenu.MapSound f (menuLift C d D lam N hC hN hi base i) := by
  intro i
  apply lift_sound
  exact hs

/-- The coefficient/exponents precede every index and every menu coordinate.
The base-circuit obligations are fulfilled separately by the actual PCP/NAND
construction; they are displayed here for modular composition. -/
theorem exists_menu_family (r k cap N : Nat → Nat)
    (f : ∀ lam, GarblingCircuit.Bounded (1+r lam) (k lam) (cap lam))
    (base : ∀ lam, Circuit (k lam+1) (matrixWidth (N lam)))
    (hlegal : ∀ lam, SourcePromise.LegalIndex (N lam))
    (hindex : PolynomiallyBounded N)
    (hgates : PolynomiallyBounded (fun lam => (base lam).gates))
    (hc : ∀ lam, ConstantSeededMenu.MapComplete (f lam) (base lam))
    (hs : ∀ lam, ConstantSeededMenu.MapSound (f lam) (base lam)) :
    ∃ C d A j, 16≤C ∧ 1≤d ∧ ∀ D,
      ∃ reduce : ∀ lam (i : Fin (actualCount C d D lam)),
          Circuit (k lam+1) (matrixWidth (actualSize C d D lam i)),
        (∀ lam i, ConstantSeededMenu.MapComplete (f lam) (reduce lam i)) ∧
        (∀ lam i, ConstantSeededMenu.MapSound (f lam) (reduce lam i)) ∧
        (∀ lam i, (reduce lam i).gates ≤ A*(actualSize C d D lam i+1)^0*(lam+1)^j) := by
  obtain ⟨C,d,hC,hd,hi⟩ := polynomial_base_has_menu_parameters N hindex
  obtain ⟨p,hp⟩ := hgates
  refine ⟨C,d,p.coefficient+3,p.degree,hC,hd,fun D => ?_⟩
  refine ⟨fun lam => menuLift C d D lam (N lam) hC (hlegal lam) (hi lam) (base lam),?_,?_,?_⟩
  · intro lam
    exact menu_complete C d D lam (N lam) hC (hlegal lam) (hi lam) (f lam) (base lam) (hc lam)
  · intro lam
    exact menu_sound C d D lam (N lam) hC (hlegal lam) (hi lam) (f lam) (base lam) (hs lam)
  · intro lam i
    exact menuLift_resource_bound C d D lam (N lam) p.coefficient p.degree hC
      (hlegal lam) (hi lam) (base lam) (hp lam) i

end NuSeal.Exploration.SeededSourceMapMenu
#print axioms NuSeal.Exploration.SeededSourceMapMenu.exists_menu_family
