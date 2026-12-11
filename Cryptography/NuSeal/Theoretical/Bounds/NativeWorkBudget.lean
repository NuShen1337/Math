import Theoretical.Transfer.NativeComplexity
import Theoretical.Bounds.NativeCCAQueryLowerBound
import Theoretical.CCA2.Source.NativeCCAGoodIndices

noncomputable section
namespace NuSeal.NativeWork
open WrapperResources EncodedOracleDAG ClassicalOracleBackend Filter

/-- A single polynomial in the charged budget, uniformly over all indices. -/
def Within (W f : ℕ → ℕ) : Prop := ∃ p : Monomial, ∀ n, f n ≤ p.eval (W n)

namespace Within
variable {W f g : ℕ → ℕ}

theorem of_poly (hW : ∀ n, n ≤ W n) (hf : PolynomiallyBounded f) : Within W f := by
  obtain ⟨p,h⟩ := hf
  exact ⟨p, fun n => (h n).trans (p.eval_mono (hW n))⟩

theorem mono (hf : Within W f) (hle : ∀ n, g n ≤ f n) : Within W g := by
  obtain ⟨p,h⟩ := hf
  exact ⟨p, fun n => (hle n).trans (h n)⟩

theorem add (hf : Within W f) (hg : Within W g) : Within W (fun n => f n+g n) := by
  obtain ⟨p,h⟩ := hf
  obtain ⟨q,t⟩ := hg
  exact ⟨p.add q, fun n => (Nat.add_le_add (h n) (t n)).trans (p.eval_add q _)⟩

theorem mul (hf : Within W f) (hg : Within W g) : Within W (fun n => f n*g n) := by
  obtain ⟨p,h⟩ := hf
  obtain ⟨q,t⟩ := hg
  exact ⟨p.mul q, fun n => by simpa using Nat.mul_le_mul (h n) (t n)⟩

theorem comp (hf : PolynomiallyBounded f) (hg : Within W g) : Within W (fun n => f (g n)) := by
  obtain ⟨p,h⟩ := hf
  obtain ⟨q,t⟩ := hg
  exact ⟨p.comp q, fun n => ((h _).trans (p.eval_mono (t n))).trans (p.eval_comp q _)⟩

end Within

theorem compile_at_budget {W n m : ℕ → ℕ} {sig : ℕ → Signature}
    (impl : ∀ i, Implementation (sig i))
    (c : ∀ i, Circuit (sig i) (n i) (m i)) (hn : Within W n)
    (hm : Within W m) (hc : Within W (fun i => (c i).program.constants))
    (hg : Within W (fun i => (c i).program.gates))
    (hq : Within W (fun i => (c i).program.calls))
    (p : Monomial) (hp : ∀ i op, measuredResource (impl i op) ≤ p.eval (W i)) :
    Within W (fun i => measuredResource (compiledPrimitive (impl i) (c i))) := by
  have J : Within W (fun i => p.eval (W i)) := ⟨p, fun _ => le_rfl⟩
  have price := (hq).mul J
  have wires := (((hn).add (hc)).add (hg)).add price
  have steps := (hc.add hg).add hq
  have total := (((hn.add hm).add wires).add steps).add price
  obtain ⟨q,h⟩ := Within.comp EncodedClassicalOriginalBackendBudget.compileBudget_polynomiallyBounded total
  refine ⟨q,fun i => le_trans ?_ (h i)⟩
  apply EncodedClassicalOriginalBackendBudget.compiled_measuredResource_le_of_sum_le
  have hcost := EncodedExtractionController.Resources.program_cost_le_calls (c i).program
    (fun op => measuredResource (impl i op)) _ (hp i)
  have hw := EncodedClassicalOriginalRecoveryResources.source_wires_le (impl i) (c i).program
  unfold QuantumOracleBackend.flatSteps
  change _ ≤ _ at hw
  simp only [ClassicalOracleBackend.Primitive.measuredResource] at hw
  omega

/-- The syntax may be polynomial in the native index while a called program
has a much larger budget. The bounds count every call in the flattened DAG. -/
theorem compile_with_prices {W n m : ℕ → ℕ} {sig : ℕ → Signature}
    (hW : ∀ i, i ≤ W i) (impl : ∀ i, Implementation (sig i))
    (c : ∀ i, Circuit (sig i) (n i) (m i)) (hn : PolynomiallyBounded n)
    (hm : PolynomiallyBounded m) (hc : PolynomiallyBounded (fun i => (c i).program.constants))
    (hg : PolynomiallyBounded (fun i => (c i).program.gates))
    (hq : PolynomiallyBounded (fun i => (c i).program.calls))
    (p : Monomial) (hp : ∀ i op, measuredResource (impl i op) ≤ p.eval (W i)) :
    Within W (fun i => measuredResource (compiledPrimitive (impl i) (c i))) :=
  compile_at_budget impl c (Within.of_poly hW hn) (Within.of_poly hW hm) (Within.of_poly hW hc)
    (Within.of_poly hW hg) (Within.of_poly hW hq) p hp

/-- Natural tester cap. Rounding is inward at primitive indices. -/
def cap (σ : ℝ) (n : ℕ) := ⌊(2:ℝ)^((n:ℝ)^σ)⌋₊

/-- The actual measured resource in this definition charges the full classical
program. The negligible bound is uniform over the indicated primitive tests. -/
def PricedTest (capAt width : ℕ) :=
  EncodedClassicalOriginalAdmission.AllowedTest (Monomial.const capAt) 0 width

theorem priced_of_allowed {p : Monomial} {n limit width : ℕ} {t : FiniteRealLaw.Test (EncodedOracleDAG.Bits width)}
    (hle : p.eval n ≤ limit) (ht : EncodedClassicalOriginalAdmission.AllowedTest p n width t) :
    PricedTest limit width t := by
  obtain ⟨c,h,e⟩ := ht
  exact ⟨c, by simpa using h.trans hle, e⟩

end NuSeal.NativeWork
