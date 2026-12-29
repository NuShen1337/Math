import Theoretical.Inverse.Phases.PeriodWord
import Theoretical.Inverse.Phases.MonomialMatrix
import Statement.Inverse.Phases.RealizationData

/-! # Composing a linear table model with its monomial representation -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable {d : ℕ}

theorem monomial_tables {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Fintype K] [Finite E] (w : Kˣ) (hw : orderOf w = m) (hk : Nat.Coprime m k)
    (hd : Nat.card (Plane K E k) = d) (hd₀ : 0 < d)
    (F : Fin 3 → LocalTable p →* (E ≃ₗ[K] E))
    (hF : ∀ i x, F i (right p x) = F (i+1) (left p x))
    (hf : ∀ v, readWord (fun i x => F i (left p x)) (mainWord p) v = w.val • v) :
    available p m d := by
  intro ξ hξ
  let z := readWord (fun i x => F i (left p x)) (mainWord p)
  obtain ⟨ρ,hρ,he⟩ := monomial z w hf hw hk ξ hξ hd
  refine ⟨hd₀,fun i => ρ.comp (F i),fun i x => congrArg ρ (hF i x),fun i x => hρ _,?_⟩
  have h := maps_word ρ (fun i x => F i (left p x)) (mainWord p)
  exact (congrArg Units.val h).trans he

theorem represented_action {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Fintype K] [Finite E] (w : Kˣ) (hw : orderOf w = m) (hk : Nat.Coprime m k)
    (hd : Nat.card (Plane K E k) = d) (hd₀ : 0 < d)
    (hh : ∃ F : Fin 3 → LocalTable p →* (E ≃ₗ[K] E),
      (∀ i x, F i (right p x) = F (i+1) (left p x)) ∧
      ∀ v, readWord (fun i x => F i (left p x)) (mainWord p) v = w.val • v) :
    available p m d := by
  obtain ⟨F,hF,hf⟩ := hh
  exact monomial_tables w hw hk hd hd₀ F hF hf

theorem period_representation [Fintype K] [Algebra (ZMod p) K]
    (w : Kˣ) (hw : orderOf w = m) (hk : Nat.Coprime m k)
    (hd : Nat.card (Plane K (Positions w → K) k) = d) (hd₀ : 0 < d) :
    available p m d := by
  have ht := linear_period (p:=p) (K:=K) w
  apply represented_action (p:=p) (k:=k) (E:=Positions w → K) (K:=K) w hw hk hd hd₀
  generalize mainWord p = l at ht ⊢
  exact ht

end BoundaryDomains.Phase
