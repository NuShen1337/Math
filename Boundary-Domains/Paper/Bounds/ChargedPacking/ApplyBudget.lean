import Theoretical.Bounds.Budget.BudgetWindow
import Theoretical.Bounds.Budget.EdgeFold
import Theoretical.Bounds.RankFace.EnergyLimit
import Paper.Bounds.Inertia.InertiaFactor

/-! # Rank reduction with the actual positive inertia of the two edge maps -/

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

variable [Fintype V] {W : Frames ℂ d r}

theorem apply_budget (U : Block ℂ d n) (hp : 4 ≤ p)
    (he : ∀ i j, E i j → (W i)ᴴ*W j = 0) :
    ∃ X : Square d, 0 ≤ X ∧ X ≤ (p/2) • (1 : Square d) ∧
      (∀ i j, E i j → (W i)ᴴ*X*W j = 0) ∧
      energy (compress U (X-1)) ≤ d/(2*p) ∧
      (X.rank:ℝ) ≤ Real.sqrt ((n:ℝ)^2+inertia E U W p) + 2*d/p := by
  have hp' : 0 < p := by linarith
  obtain ⟨S,G,hg,hs,hr⟩ := factor_inertia (firstMap E U W) (secondMap E U W) hp'
  let f := (code n ∘ₗ compress U + S ∘ₗ code d).prod (G.rangeRestrict ∘ₗ code d)
  obtain ⟨X,hx,hu,hf,hc,hd⟩ := reduce_rank f (show 2 ≤ p/2 by linarith)
  have hz : f (X-1) = 0 := by rw [map_sub,hf,sub_self]
  have h₁ : code n (compress U (X-1)) + S (code d (X-1)) = 0 := congrArg Prod.fst hz
  have h₂ : G (code d (X-1)) = 0 :=
    congrArg (fun a => (a.2 : EdgeSpace r)) hz
  have hh : (X-1)ᴴ = X-1 := by
    rw [conjTranspose_sub,hx.posSemidef.isHermitian.eq,conjTranspose_one]
  have ht := edge_fold hh hg h₁ h₂
  rw [map_sub,vanish_test he,sub_zero] at ht
  refine ⟨X,hx,hu,edge_entry ht,budget_window hp' hs hh h₁ hc,hd.trans ?_⟩
  rw [Module.finrank_prod,herm_dim,Nat.cast_add,Nat.cast_pow]
  have h : finrank ℝ (LinearMap.range G) ≤ inertia E U W p := hr
  refine add_le_add (Real.sqrt_le_sqrt (by gcongr)) (le_of_eq ?_)
  ring

end BoundaryDomains.Bounds.Budget
