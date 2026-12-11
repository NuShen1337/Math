import Theoretical.Source.SourceMapResourcesPadding
import Theoretical.Primitives.EncodedOTSupportMenuResources
import Theoretical.Transfer.PositiveExactCoverAdapter
import MathlibImports

/-! # Every-coordinate resource transport for the exact source menu

A single polynomially bounded base source dimension and base NAND map suffice
for every coordinate. The coefficient and exponent need only exist; no numeric
PCP exponent is required. This modular theorem accepts the base map as an
input. The checked construction is assembled in `NuSeal.SupportConstructedMap` and
instantiated with this menu adapter in `NuSeal.ConstructedSourceMenu`.
-/
namespace NuSeal.SourceMapResources
open NandArithmetic EncodedOTSupportMenu WrapperResources

/-- Every enumerated coordinate is legal, including coordinates outside G. -/
theorem actualSize_legal (C d D lam : Nat) (hC : 16≤C)
    (i : Fin (actualCount C d D lam)) : SourcePromise.LegalIndex (actualSize C d D lam i) := by
  obtain ⟨e, he⟩ := ((mem_actualRoleSourceMenu_iff C d D lam _).mp (actualSize_mem C d D lam i)).1
  refine ⟨e, ?_, he⟩
  have hh := actualSize_ge_sixteen C d D lam hC i
  rw [he] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh

theorem base_le_actualSize (C d D lam N : Nat)
    (hbase : N ≤ reductionIndexBound C d lam) (i : Fin (actualCount C d D lam)) :
    N ≤ actualSize C d D lam i :=
  hbase.trans ((mem_actualRoleSourceMenu_iff C d D lam _).mp (actualSize_mem C d D lam i)).2.1

/-- This graph is constructed for all menu coordinates, without testing G. -/
noncomputable def menuLift (C d D lam N : Nat) (hC : 16≤C)
    (hN : SourcePromise.LegalIndex N) (hbase : N≤reductionIndexBound C d lam)
    {k : Nat} (base : Circuit k (matrixWidth N)) (i : Fin (actualCount C d D lam)) :
    Circuit k (matrixWidth (actualSize C d D lam i)) :=
  liftReduction base (actualSize C d D lam i)
    (lt_of_lt_of_le (by decide : 0<16) (SourcePromise.legalIndex_ge_sixteen N hN))
    (base_le_actualSize C d D lam N hbase i)
    (SourcePromise.legalIndex_dvd_of_le N _ hN (actualSize_legal C d D lam hC i)
      (base_le_actualSize C d D lam N hbase i))

@[simp] theorem menuLift_gates (C d D lam N : Nat) (hC : 16≤C)
    (hN : SourcePromise.LegalIndex N) (hbase : N≤reductionIndexBound C d lam)
    {k : Nat} (base : Circuit k (matrixWidth N)) (i : Fin (actualCount C d D lam)) :
    (menuLift C d D lam N hC hN hbase base i).gates = base.gates+3 := by
  simp [menuLift]

theorem menuLift_complete (C d D lam N : Nat) (hC : 16≤C)
    (hN : SourcePromise.LegalIndex N) (hbase : N≤reductionIndexBound C d lam)
    {r k cap : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (base : Circuit k (matrixWidth N)) (hc : MapComplete f base) :
    ∀ i, MapComplete f (menuLift C d D lam N hC hN hbase base i) := by
  intro i
  apply liftReduction_complete
  · exact SourcePromise.legalIndex_divisible_sixteen N hN
  · exact hc

theorem menuLift_sound (C d D lam N : Nat) (hC : 16≤C)
    (hN : SourcePromise.LegalIndex N) (hbase : N≤reductionIndexBound C d lam)
    {r k cap : Nat} (f : GarblingCircuit.Bounded (1+r) k cap)
    (base : Circuit k (matrixWidth N)) (hs : MapSound f base) :
    ∀ i, MapSound f (menuLift C d D lam N hC hN hbase base i) := by
  intro i
  apply liftReduction_sound
  exact hs

/-- Exact shape of hreduce in the final T2/T3 signatures. The source-size
exponent is zero: the repeated matrix bits are output wires, not extra gates. -/
theorem menuLift_resource_bound (C d D lam N A j : Nat) (hC : 16≤C)
    (hN : SourcePromise.LegalIndex N) (hbase : N≤reductionIndexBound C d lam)
    {k : Nat} (base : Circuit k (matrixWidth N))
    (hg : base.gates≤A*(lam+1)^j) (i : Fin (actualCount C d D lam)) :
    (menuLift C d D lam N hC hN hbase base i).gates ≤
      (A+3)*(actualSize C d D lam i+1)^0*(lam+1)^j := by
  rw [menuLift_gates]
  simpa using add_constant_le_monomial lam base.gates A j 3 hg

/-- An existential fixed polynomial envelope is enough to choose valid C,d.
Both are chosen before lam; there is no uniform bound over all PCP reductions. -/
theorem polynomial_base_has_menu_parameters (N : Nat → Nat) (hN : PolynomiallyBounded N) :
    ∃ C d, 16≤C ∧ 1≤d ∧ ∀ lam, N lam≤reductionIndexBound C d lam := by
  obtain ⟨p,hp⟩ := hN
  refine ⟨max 16 p.coefficient,max 1 p.degree,le_max_left _ _,le_max_left _ _,?_⟩
  intro lam
  apply (hp lam).trans
  unfold Monomial.eval reductionIndexBound
  exact Nat.mul_le_mul (le_max_right _ _)
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- One base NAND family discharges the final signatures at every coordinate.
This theorem does not assert the existence of the external base PCP circuit. -/
theorem exists_menu_family
    (r k cap N : Nat → Nat)
    (f : ∀ lam, GarblingCircuit.Bounded (1+r lam) (k lam) (cap lam))
    (base : ∀ lam, Circuit (k lam) (matrixWidth (N lam)))
    (hlegal : ∀ lam, SourcePromise.LegalIndex (N lam))
    (hindex : PolynomiallyBounded N)
    (hgates : PolynomiallyBounded (fun lam => (base lam).gates))
    (hc : ∀ lam, MapComplete (f lam) (base lam))
    (hs : ∀ lam, MapSound (f lam) (base lam)) :
    ∃ C d A j, 16≤C ∧ 1≤d ∧ ∀ D,
      ∃ reduce : ∀ lam (i : Fin (actualCount C d D lam)),
          Circuit (k lam) (matrixWidth (actualSize C d D lam i)),
        (∀ lam i, MapComplete (f lam) (reduce lam i)) ∧
        (∀ lam i, MapSound (f lam) (reduce lam i)) ∧
        (∀ lam i, (reduce lam i).gates ≤
          A*(actualSize C d D lam i+1)^0*(lam+1)^j) := by
  obtain ⟨C,d,hC,hd,hi⟩ := polynomial_base_has_menu_parameters N hindex
  obtain ⟨p,hp⟩ := hgates
  refine ⟨C,d,p.coefficient+3,p.degree,hC,hd,fun D => ?_⟩
  refine ⟨fun lam => menuLift C d D lam (N lam) hC (hlegal lam) (hi lam) (base lam),?_,?_,?_⟩
  · intro lam
    exact menuLift_complete C d D lam (N lam) hC (hlegal lam) (hi lam) (f lam) (base lam) (hc lam)
  · intro lam
    exact menuLift_sound C d D lam (N lam) hC (hlegal lam) (hi lam) (f lam) (base lam) (hs lam)
  · intro lam i
    exact menuLift_resource_bound C d D lam (N lam) p.coefficient p.degree hC
      (hlegal lam) (hi lam) (base lam) (hp lam) i

/-- The already-proved positive exact-cover normalization inherits any
polynomial row/column bound. This step does not assume a running time. -/
theorem normalization_index_polynomial (U J K : Nat → Nat)
    (S : ∀ lam, Fin (U lam) → Fin (J lam) → Int)
    (hK : ∀ lam, 0<K lam) (hKJ : ∀ lam, K lam≤J lam)
    (hU : PolynomiallyBounded U) (hJ : PolynomiallyBounded J) :
    PolynomiallyBounded (fun lam =>
      (SourcePromise.exactCoverSource (SourcePromise.padEmptyColumns (S lam) (K lam))
        (K lam) (hK lam)).index) := by
  have hsum : PolynomiallyBounded (fun lam => U lam+J lam+1) :=
    polynomiallyBounded_add (polynomiallyBounded_add hU hJ) (polynomiallyBounded_const 1)
  have hsquare := polynomiallyBounded_mul hsum hsum
  apply polynomiallyBounded_of_le
    (polynomiallyBounded_add (polynomiallyBounded_const 64)
      (polynomiallyBounded_mul (polynomiallyBounded_const 4) hsquare))
  intro lam
  have h := (SourcePromise.exactCoverSource_index_bound
    (SourcePromise.padEmptyColumns (S lam) (K lam)) (K lam) (hK lam)).trans
      (SourcePromise.padEmptyColumns_normalization_bound (U lam) (J lam) (K lam) (hKJ lam))
  apply h.trans
  have hm : max 16 (SourcePromise.normalizationCopies (U lam) (J lam)^2) ≤
      16+SourcePromise.normalizationCopies (U lam) (J lam)^2 := max_le (by omega) (by omega)
  have hh := Nat.mul_le_mul_left 4 hm
  simpa [SourcePromise.normalizationCopies,pow_two,Nat.mul_add,Nat.mul_assoc] using hh

/-- A conventional natural-coefficient polynomial clock has one fixed
monomial majorant. This converts a supplied standard polytime clock, but does
not pretend to construct a NAND simulator for its Turing machine. -/
theorem polynomial_eval_polynomiallyBounded (p : Polynomial Nat) :
    PolynomiallyBounded (fun n => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using polynomiallyBounded_add hp hq
  | monomial d a =>
    refine ⟨⟨a,d⟩,fun n => ?_⟩
    simp only [Polynomial.eval_monomial,Monomial.eval]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega : n≤n+1) d)

end NuSeal.SourceMapResources

#print axioms NuSeal.SourceMapResources.menuLift_complete
#print axioms NuSeal.SourceMapResources.menuLift_sound
#print axioms NuSeal.SourceMapResources.menuLift_resource_bound
#print axioms NuSeal.SourceMapResources.polynomial_base_has_menu_parameters
#print axioms NuSeal.SourceMapResources.normalization_index_polynomial
#print axioms NuSeal.SourceMapResources.polynomial_eval_polynomiallyBounded

#print axioms NuSeal.SourceMapResources.exists_menu_family
