import Statement.Bounds.Spectra.ArithmeticSpectrum
import Theoretical.Bounds.Heights.ProductHeight
import Theoretical.Bounds.Heights.LogPolynomial
import Theoretical.Bounds.Heights.PenalizedLimit

/-! # The two arithmetic prices use the degree of the entry field -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

open Matrix Polynomial
open scoped ComplexOrder Matrix

variable {n : ℕ} {H : Square n}

open NumberField Height Module

theorem descent (g : AlgebraicGram) :
    ∃ z : entryField g, algebraMap (entryField g) ℂ z = (pseudoDet (data g) : ℂ) :=
  pseudo_in_base (H := g.mat) (algebraMap (entryField g) ℂ) (overEntries g) rfl g.pos g.nonzero g.trace

theorem integral_root (g : AlgebraicGram) (i : Fin (data g).size) :
    IsIntegral (entryField g) ((data g).value i : ℂ) := by
  refine ⟨(overEntries g).charpoly,(overEntries g).charpoly_monic,?_⟩
  rw [← eval_map,← Matrix.charpoly_map]
  change g.mat.charpoly.eval ((data g).value i : ℂ) = 0
  rw [g.pos.isHermitian.charpoly_eq,eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (show Fin g.dimension from i)) ?_
  rw [eval_sub,eval_X,eval_C,sub_eq_zero]
  rfl

theorem finite_splitting (g : AlgebraicGram) :
    FiniteDimensional (entryField g) (eigenField g) := by
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  exact integral_root g i

instance eigenNumbers (g : AlgebraicGram) : NumberField (eigenField g) := by
  let := finite_splitting g
  exact NumberField.of_module_finite (entryField g) (eigenField g)

theorem first_bound (g : AlgebraicGram) : -log (pseudoDet (data g)) ≤ firstPrice g := by
  obtain ⟨z,hz⟩ := descent g
  have he : {x : ℝ | ∃ w : entryField g, (w:ℂ) = (pseudoDet (data g) : ℂ) ∧ logHeight₁ w = x} =
      {logHeight₁ z} := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hwz : w = z := Subtype.ext (hw.trans hz.symm)
      simp [hwz]
    · rintro (rfl : x = _)
      exact ⟨z,hz,rfl⟩
  rw [firstPrice,he,csSup_singleton]
  exact price_one _ z hz

theorem second_bound (g : AlgebraicGram) : -log (pseudoDet (data g)) ≤ secondPrice g := by
  obtain ⟨z,hz⟩ := descent g
  let := finite_splitting g
  exact price_two (data g) z (eigen g) hz (eigenField g).val (fun _ => rfl)

theorem priced_limit {J : Type*} [Nonempty J] (f : J → AlgebraicGram) :
    ∀ W : AlgebraicGram → ℝ, W = firstPrice ∨ W = (fun g => secondPrice g) →
      Tendsto (fun s => ⨆ j, potential s (data (f j)) - cost s (W (f j)) (data (f j)))
        (𝓝[>] 0) (𝓝 (upper (mass 0) (Set.range fun j => data (f j)))) := by
  rintro _ (rfl|rfl)
  · exact penalized fun j => first_bound (f j)
  · exact penalized fun j => second_bound (f j)

theorem cost_requirement {J : Type*} (f : J → AlgebraicGram)
    {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (h0 : upper (mass 0) (Set.range fun j => data (f j)) = 1-1/A)
    {g : ℝ → J} (hg : Tendsto (fun s => potential s (data (f (g s)))) (𝓝[>] 0) (𝓝 (1-1/a)))
    (hx : x < (a-A)/(A*a)) :
    ∀ W : AlgebraicGram → ℝ, W = firstPrice ∨ W = (fun j => secondPrice j) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), x < cost s (W (f (g s))) (data (f (g s))) := by
  have ht : x < (1-1/a) - upper (mass 0) (Set.range fun j => data (f j)) := by
    rw [h0]
    exact hx.trans_eq (by field_simp; ring)
  rintro _ (rfl|rfl)
  · exact price_floor (a := fun j => data (f j)) (W := fun j => firstPrice (f j))
      (g := g) (fun j => first_bound (f j)) hg ht
  · exact price_floor (a := fun j => data (f j)) (W := fun j => secondPrice (f j))
      (g := g) (fun j => second_bound (f j)) hg ht

end BoundaryDomains.Bounds.LogPotential
