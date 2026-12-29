import Theoretical.Inverse.ClockProgram.SourceMetric
import Paper.Inverse.Transfer.PolynomialMap
import Paper.Inverse.TraceAlgebra.SupportFormula

/-! # Equality between support-price accounting and the limiting value -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem limit_charges [Fintype J] (L : J → Expr V)
    {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    {S : Scale (Tracial.Product w)} (ht : ∀ X, S.tr X=(Tracial.tau w X).re)
    (h : ∀ f : V → Tracial.Product w, (∀ i, f i ∈ unitary _) →
      r ≤ ∑ j, S.rk (value f (L j))) : r ≤ limiting .complex L := by
  obtain ⟨f,P,hf,hp,he⟩ := (Tracial.support_formula L w hw).1
  refine (h f hf).trans_eq (Eq.trans ?_ he)
  refine sum_congr rfl fun i _ => ?_
  rw [Scale.rk,ht,value,RankRing.source_value]
  let X := Tracial.polynomial f (L i)
  have ha : Tracial.Supports X (S.rs X) :=
    ⟨sa (S.proj _),Free.sq (S.proj _),S.fixed _,S.kills _⟩
  rw [← (hp i).unique ha]

end BoundaryDomains.Controller
