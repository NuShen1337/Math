import Theoretical.Probability.FiniteVariation
import OAI.Computability.UniqueGames.Games.CompletedSamplingLemmas

/-! Exact conversion of the existing finite real laws to the official OAI
finite game distributions. No law, support, or independence assumptions are added. -/
noncomputable section
namespace NuSeal.Exploration.HolensteinBridge
open scoped BigOperators
open OAI.UniqueGamesTheorem.Foundations.Games

/-- Same mass function, with the same nonnegativity and normalization proofs. -/
def toDistribution {Ω : Type*} [Fintype Ω] (μ : FiniteRealLaw Ω) : FiniteDistribution Ω :=
  ⟨μ.weight, μ.nonneg, μ.total⟩

@[simp] theorem toDistribution_weight {Ω : Type*} [Fintype Ω]
    (μ : FiniteRealLaw Ω) (x : Ω) : (toDistribution μ).weight x = μ.weight x := rfl

/-- OAI uses Bool events; NuSeal uses proposition indicators. -/
theorem probability_toDistribution {Ω : Type*} [Fintype Ω]
    (μ : FiniteRealLaw Ω) (P : Ω → Prop) [DecidablePred P] :
    (toDistribution μ).probability (fun x => decide (P x)) = μ.prob P := by
  classical
  simp [FiniteDistribution.probability, FiniteRealLaw.prob, FiniteRealLaw.expect,
    FiniteRealLaw.indicator, toDistribution, mul_ite]

@[simp] theorem toDistribution_map {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : FiniteRealLaw Ω) (f : Ω → Γ) :
    toDistribution (μ.map f) = (toDistribution μ).pushforward f := rfl

@[simp] theorem toDistribution_iid {Ω : Type*} [Fintype Ω]
    (μ : FiniteRealLaw Ω) (t : Nat) :
    toDistribution (μ.iid t) = (toDistribution μ).iid t := rfl

end NuSeal.Exploration.HolensteinBridge

#print axioms NuSeal.Exploration.HolensteinBridge.probability_toDistribution
#print axioms NuSeal.Exploration.HolensteinBridge.toDistribution_map
#print axioms NuSeal.Exploration.HolensteinBridge.toDistribution_iid
