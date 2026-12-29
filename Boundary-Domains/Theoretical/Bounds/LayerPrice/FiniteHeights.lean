import Theoretical.Bounds.LayerPrice.PriceSupport

/-! # Measurability through the finite set of spectral masks -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral

open MeasureTheory
variable [Fintype V] {W : Frames ℂ d r} {D : ∀ i, Square (r i)}

theorem finite_height (h : H.PosDef) (z : ℝ) :
    ∃ (f : ℝ → Fin d → Bool) (g : (Fin d → Bool) → Square d),
      Measurable f ∧ ∀ w, g (f w) = spectral h (Real.exp (w+z)) := by
  let f := fun (w : ℝ) (i : Fin d) =>
    if Real.exp (w+z) < h.isHermitian.eigenvalues i then true else false
  let g := fun (b : Fin d → Bool) =>
    conjStarAlgAut ℂ (Square d) h.isHermitian.eigenvectorUnitary
      (Matrix.diagonal (fun i => if b i then (1:ℂ) else 0))
  refine ⟨f,g,Measurable.of_eval fun i => ?_,fun w => ?_⟩
  · exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  simp [g,spectral,f]
  rfl

theorem price_measurable (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (p : ℝ) : Measurable (atLevel E W h hD p) := by
  obtain ⟨a,b,ha,hb⟩ := finite_height h 0
  choose f g hf hg using fun i => finite_height (hD i) (Real.log (1+p))
  let M := (Fin d → Bool) × (∀ i, Fin (r i) → Bool)
  let q : ℝ → M := fun w => (a w,fun i => f i w)
  let F : M → ℝ := fun z => costOf E W p (b z.1) (fun i => g i (z.2 i))
  have hm : Measurable q := ha.prodMk (Measurable.of_eval hf)
  have he : atLevel E W h hD p = F ∘ q := by
    ext w
    simp only [Function.comp_apply,F,q,hb,hg,add_zero,atLevel]
  rw [he]
  exact (measurable_of_countable F).comp hm

theorem price_integrable (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (p L : ℝ) :
    IntegrableOn (atLevel E W h hD p) (Set.Ioo (0:ℝ) L) := by
  apply IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    (price_measurable E W h hD p).aestronglyMeasurable (2*d)
  exact Filter.Eventually.of_forall fun w => by
    obtain ⟨ha,hb⟩ := at_bounds E W h hD p w
    rwa [Real.norm_eq_abs,abs_of_nonneg ha]

end BoundaryDomains.Bounds.Budget
