import Paper.Inverse.Continuity.LightReverse
import Theoretical.Inverse.Continuity.ModelBounds
import Paper.Inverse.Window.SmallWindow
import Paper.Inverse.Programs.OrderWindow
import Paper.Inverse.Programs.RankModels

/-! # Full score and the existence of simultaneous models -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Program

variable [Fintype J] (L : J → Row V) (f : J → Expr V)

theorem light_strict (h : ∀ j, ∀ {m : ℕ} (X : Table V m), (L j).value X = eval X (f j)) :
    strict .complex (lightGraph L) = amount L ↔ Nonempty (RankModel .complex f) := by
  rw [← strict_iff_rank]
  have hlo : best .complex f 0 / 2^200 ≤ (amount L:ℝ) - strict .complex (lightGraph L) := by
    refine light_reading le_rfl fun d hd => ?_
    exact (div_le_div_of_nonneg_right (best_le .complex f 0 hd) (by norm_num)).trans
      (light_reverse L f (fun j => h j) hd)
  have hhi : (amount L:ℝ) - strict .complex (lightGraph L) ≤ best .complex f 0 := by
    refine build_bound (k := 11) (by decide) le_rfl fun d hd => ?_
    exact (light_price L f (fun j => h j) hd le_rfl).trans
      (div_le_self (price_nonneg _ _ _ _) (by norm_num))
  rw [div_le_iff₀ (by norm_num)] at hlo
  constructor
  · intro he
    rw [he,sub_self,zero_mul] at hlo
    exact hlo.antisymm (best_nonneg _ _ _)
  · intro he
    rw [he] at hlo hhi
    exact (le_of_sub_nonneg (nonneg_of_mul_nonneg_left hlo (by norm_num))).antisymm
      (sub_nonpos.mp hhi)

theorem light_defect (h : ∀ j, ∀ {m : ℕ} (X : Table V m), (L j).value X = eval X (f j))
    (t : ℝ) (hz : 0 < z) (ht : z ≤ 1/40) :
    t^2 * best .complex f t / 2^200 - (Fintype.card J:ℝ) * z^2 ≤
      (amount L:ℝ) - soft .complex (lightGraph L) := by
  refine le_trans (light_reading (E := lightGraph L) hz.le ?_)
    (sub_le_sub_left (soft_le_envelope .complex _ hz) _)
  intro m hm
  obtain ⟨Y,hy,hu⟩ := light_mean (F := .complex) L f (fun j => h j) hm hz.le ht
  rw [sub_le_iff_le_add',div_le_iff₀ (by norm_num),mul_comm _ ((2:ℝ)^200)]
  exact (mul_le_mul_of_nonneg_left ((best_le .complex f t hm).trans (price_le f t hy))
    (sq_nonneg t)).trans ((eval_hs_lower f t hm Y).trans hu)

theorem light_soft (h : ∀ j, ∀ {m : ℕ} (X : Table V m), (L j).value X = eval X (f j)) :
    soft .complex (lightGraph L) = amount L ↔ Nonempty (HSModel .complex f) := by
  rw [← limiting_iff_model]
  constructor
  · intro he
    refine le_antisymm (limiting_le fun t ht => ?_)
      ((best_nonneg .complex f 1).trans (best_le_limiting .complex f one_pos))
    have hx : t^2 * best .complex f t / 2^200 ≤ 0 := by
      apply vanishing_square (c := (Fintype.card J:ℝ))
      intro z hz hl
      have hr := light_defect L f h t hz hl
      rw [he,sub_self] at hr
      exact sub_nonpos.mp hr
    rw [div_le_iff₀ (by norm_num),zero_mul] at hx
    exact nonpos_of_mul_nonpos_right hx (by positivity)
  · intro he
    have hh : soft .complex (lightGraph L) ≤ amount L := by
      refine (soft_le_envelope _ _ (by norm_num : (0:ℝ) < 1/40)).trans ?_
      exact envelope_le (by norm_num) fun _ hd _ hp =>
        hp.le_optimum.trans (light_cap _ L hd (by norm_num) (by norm_num))
    have hb : (amount L:ℝ) - soft .complex (lightGraph L) ≤ limiting .complex f := by
      refine build_limiting (k := 11) (by decide) (K := 1) one_pos (ρ := 1) one_pos ?_
      intro z hz _ m hm
      rw [div_one]
      exact (light_price L f (fun j => h j) hm hz).trans
        (div_le_self (price_nonneg _ _ _ _) (by norm_num))
    exact hh.antisymm (sub_nonpos.mp (hb.trans_eq he))

end BoundaryDomains.Compiler
