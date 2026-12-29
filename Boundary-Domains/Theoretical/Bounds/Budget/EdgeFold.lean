import Statement.Bounds.Budget.ChargeMaps
import Theoretical.Bounds.Budget.CodeInverse

/-! # Folding the complementary coordinates into the first block -/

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

variable {W : Frames ℂ d r}
variable {S : Herm d →ₗ[ℝ] Herm n} {G : Herm d →ₗ[ℝ] EdgeSpace r}

theorem edge_entry (h : test E W X = 0) (i j : V) (he : E i j) :
    (W i)ᴴ * X * W j = 0 := by
  ext a b
  have hz := congrArg (fun v : EdgeSpace r => v ⟨i,j,a,b⟩) h
  simpa [test,he] using hz

theorem edge_fold (hx : Xᴴ = X) (hu : secondMap E U W = firstMap E U W ∘ₗ S + G)
    (hc : code n (compress U X) + S (code d X) = 0) (hr : G (code d X) = 0) :
    test E W X = 0 := by
  have he := congrArg (fun f : Herm d →ₗ[ℝ] EdgeSpace r => f (code d X)) hu
  change test E W (unpack d (code d X) - sandwich U (compress U (unpack d (code d X)))) =
    test E W (sandwich U (unpack n (S (code d X)))) + G (code d X) at he
  rw [unpack_code hx,hr,add_zero,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hc),
    map_neg,unpack_code (compress_hermitian U hx),map_neg,map_neg,map_sub] at he
  rwa [sub_eq_iff_eq_add,neg_add_cancel] at he

theorem vanish_test (he : ∀ i j, E i j → (W i)ᴴ*W j = 0) : test E W 1 = 0 := by
  ext ⟨i,j,a,b⟩
  by_cases h : E i j
  · simp [test,h,he i j h]
  simp [test,h]

end BoundaryDomains.Bounds.Budget
