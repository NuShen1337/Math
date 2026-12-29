import Paper.Inverse.JointCosts.TwoStrict
import Paper.Inverse.Divisibility.ProgramRealization

/-! # A strict dyadic price bound gives actual graph witnesses at comparable orders -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

variable {f : J → Expr W}

theorem strict_target (h : Compiled f G q K ρ) (hd : 0 < d)
    (hp : price F f d 0 ≤ best F f 0 + t) :
    Reaches F G.Adj 0 (strict F G.Adj - t) (11*(d*Factor.multiplier F)) := by
  have hk := Compiler.multiplier_positive F
  apply (reaches_iff (by positivity) le_rfl).mpr
  linarith [h.strictWrite F d hd,h.strictValue F]

theorem strict_path (h : Compiled f G q K ρ) (hk : 0 < k)
    (hf : ∀ᶠ n : ℕ in atTop, price F f (k*2^n) 0 ≤ best F f 0 + loss n) :
    ∀ᶠ n : ℕ in atTop, Reaches F G.Adj 0 (strict F G.Adj-loss n)
      ((11*(k*Factor.multiplier F))*2^n) := by
  filter_upwards [hf] with n hn
  rw [show 11*(k*Factor.multiplier F)*2^n = 11*(k*2^n*Factor.multiplier F) by ring]
  exact strict_target h (by positivity) hn

theorem strict_both (h : Compiled f G q K ρ) (hk : 0 < k)
    (hr : ∀ᶠ n : ℕ in atTop, price .rational f (k*2^n) 0 ≤ best .rational f 0 + loss n)
    (hc : ∀ᶠ n : ℕ in atTop, price .complex f (k*2^n) 0 ≤ best .complex f 0 + loss n) :
    NearStrict G := by
  exact common_near (by unfold Factor.multiplier; positivity) (by unfold Factor.multiplier; positivity)
    (strict_path h hk hr) (strict_path h hk hc)

end BoundaryDomains.Joint
