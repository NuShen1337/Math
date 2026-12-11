import Theoretical.Encryption.WrapperResources
import MathlibImports

/-! A finite maximum proves the correct order of nonuniform resource quantifiers.
The resource bound is fixed before every index, even when the finite advice
space grows with the security parameter. No uniform advice generator is used. -/
noncomputable section
namespace NuSeal.FiniteFamilyResourceEnvelope
open WrapperResources

/-- Pointwise finite maximizers form one allowed nonuniform selection. Applying
its polynomial-family bound gives a single envelope for every advice value. -/
theorem uniform_of_every_selection
    (Index : Nat → Type*) [∀ N, Fintype (Index N)] [∀ N, Nonempty (Index N)]
    (resource : ∀ N, Index N → Nat)
    (hfamily : ∀ selected : ∀ N, Index N,
      PolynomiallyBounded (fun N => resource N (selected N))) :
    ∃ bound : Monomial, ∀ N index, resource N index ≤ bound.eval N := by
  classical
  have hmax : ∀ N, ∃ index : Index N, ∀ other, resource N other ≤ resource N index := by
    intro N
    obtain ⟨index, _, hindex⟩ :=
      Finset.exists_max_image Finset.univ (resource N) Finset.univ_nonempty
    exact ⟨index, fun other => hindex other (Finset.mem_univ other)⟩
  choose selected hselected using hmax
  obtain ⟨bound, hbound⟩ := hfamily selected
  exact ⟨bound, fun N index => (hselected N index).trans (hbound N)⟩

end NuSeal.FiniteFamilyResourceEnvelope

#print axioms NuSeal.FiniteFamilyResourceEnvelope.uniform_of_every_selection
