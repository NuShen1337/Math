import Paper.Foundations.ConcreteForms.ChosenCenters
import Paper.Foundations.ConcreteForms.HermitianTriangle

/-! # Common coordinates for the exact energy and the three projected tangents -/

noncomputable section
namespace BoundaryDomains.Forms

open RankCost Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {A B C : Sq d}

variable {G : Type} [Group G] [Fintype G] {ρ σ τ : G →* Sq d} [NeZero d]

variable {X : Type} [Group X] [Fintype X] {i j : X →* G} {c : X → X →* G}

theorem CentralPair.tangent_energy (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η)
    (ht : Adjacent i j ρ σ δ) (hu : Adjacent i j σ τ δ) (hv : Adjacent i j τ ρ δ)
    (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (hx : metricLoss A B C ≤ sInf {x | ∃ U V W, Admissible ρ U ∧ Admissible σ V ∧
      Admissible τ W ∧ metricLoss U V W = x} + η/2) :
    frobeniusSquare (relativeTangent A B) + frobeniusSquare (relativeTangent B C) +
      frobeniusSquare (relativeTangent A C) ≤ 2^42 * (δ + η) := by
  rw [(tangent_trace ha.1 hb.1).2,(tangent_trace hb.1 hk.1).2,
    (tangent_trace ha.1 hk.1).2,energy_comm A C]
  exact hc.chosen_forms hp hn hbnd hd he ht hu hv ha hb hk hx

end BoundaryDomains.Forms
