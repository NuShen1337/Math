import Paper.Inverse.CornerPayment.LimitingPenalty
import Paper.Inverse.FiniteTrace.SourceFactor
import Theoretical.Inverse.FactorDimension.FactorModel

/-! # One support calculus for every graph and every corner of a cofinal product -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

open Filter Topology

theorem support_payment
    (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    ∃ D : Scale (Tracial.Product w), (∀ a, D.tr a=(Tracial.tau w a).re) ∧
      (∀ a, CutAt (Tracial.tau w) a (D.rs a)) ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin n × Fin n)), Covers G e → 0 < n →
      ∀ P H Z X : Tracial.Product w, IsStarProjection H → Between H H Z →
        IsStarProjection P → H*P=P → star X=X →
        D.rk (paid n P Z X) ≤ soft .complex G.Adj/n * D.tr H + ((n:ℝ)+1)*account D e P Z X := by
  have ht := Tracial.fixed_factor w hw
  obtain ⟨D,hD,hu⟩ := factor_model ht
  exact ⟨D,hD,hu,fun _ _ he hn _ _ _ _ => product_corner he hn hw hD⟩

end BoundaryDomains.Payment
