import Statement.Inverse.Construction.Definitions

/-! # The two boundary lines and the uniform estimate in the interior -/

noncomputable section
namespace BoundaryDomains.Rates

open Filter Topology
open scoped Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

structure Law (A : SimpleGraph W) (q : ℕ) (f : ℝ → ℝ) : Prop where
  endpoints : ∀ F : Coeff, strict F A.Adj = q ∧ soft F A.Adj = q
  missing : ∀ F : Coeff, ∀ d, ¬ Reaches F A.Adj 0 q d
  bounds : ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧
    (∀ F : Coeff, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, Minimum F A.Adj 0 (q-ε) d ∧ 1/ε ≤ (d:ℝ) ∧ (d:ℝ) ≤ C/ε) ∧
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ F : Coeff,
      ∃ d : ℕ, Minimum F A.Adj z q d ∧ a*f z ≤ (d:ℝ) ∧ (d:ℝ) ≤ b*f z ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∃ D : ℕ, Minimum F A.Adj z (q-ε) D ∧
            min (1/ε) (a*f z) ≤ (D:ℝ) ∧ (D:ℝ) ≤ min (C/ε) (b*f z)

end BoundaryDomains.Rates
