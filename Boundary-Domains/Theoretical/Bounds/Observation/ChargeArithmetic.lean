import Statement.Bounds.LayerPrice.ChargeData

/-! # Normalizing the dimension loss in the height integral -/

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
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

theorem adjust_bound {N f l w s A : ℝ} (hn : 0 < N) (ht : 0 < T) (hf : 0 ≤ f)
    (hl : 0 ≤ l) (hw : w ≤ A)
    (h : N*T*A ≤ s*(N*T+f)+N+N*l) :
    w/(1+f/(N*T)) ≤ s+(1+l)/T := by
  have hp : 0 < N*T := by positivity
  apply (div_le_iff₀ (by positivity : 0 < 1+f/(N*T))).mpr
  apply (mul_le_mul_iff_right₀ hp).mp
  refine (mul_le_mul_of_nonneg_left hw hp.le).trans (h.trans ?_)
  have he : N*T*((s+(1+l)/T)*(1+f/(N*T))) =
      s*(N*T+f)+N+N*l+f*((1+l)/T) := by field_simp; ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem loss_small [Nonempty V] (ht : 0 < T) (hd : d ≤ n) :
    (Fintype.card V:ℝ)*T*(4*Fintype.card V*d/parameter V T) ≤ n := by
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have he : (Fintype.card V:ℝ)*T*(4*Fintype.card V*d/parameter V T) = 4*d/5 := by
    unfold parameter
    field_simp
  rw [he]
  exact (show 4*(d:ℝ)/5 ≤ d by linarith [Nat.cast_nonneg (α:=ℝ) d]).trans
    (by exact_mod_cast hd)

end BoundaryDomains.Bounds.Budget
