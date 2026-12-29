import Theoretical.Inverse.Orders.SlowIndex
import Theoretical.Inverse.Orders.BlockPrograms
import Theoretical.Inverse.Programs.ProgramPrice

/-! # A single sequence of tuples, one in every physical order -/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
variable {V : Type*} {d m k : ℕ} {F : Coeff}
variable {z : ℝ}

theorem copy_to (X : Table V d) (hx : Feasible F X) (k r n : ℕ) (e : d*k + r = n) :
    ∃ Y : Table V n, Feasible F Y ∧
      (∀ v, Y v = e ▸ diagonalPair (amplify k (X v),(1 : Square r))) ∧
      (∀ f : Expr V, ∀ t : ℝ, 0 ≤ t →
        badCount (eval Y f) t = badCount (eval X f) t * k +
          badCount (eval (fun _ : V => (1 : Square r)) f) t) ∧
      (∀ f : Expr V, let A := eval X f
                     let B := eval (fun _ : V => (1 : Square r)) f
                     ((eval Y f)ᴴ * eval Y f).trace = (Aᴴ * A).trace*k + (Bᴴ * B).trace) := by
  subst n
  refine ⟨_,(hx.amplify k).pair (feasible_identity F r),fun _ => rfl,?_,fun f => pad_trace X f k r⟩
  intro f t ht
  rw [pair_eval,amplified_eval,pair_count _ _ ht,repeated_count _ _ ht]

theorem slow_copy {a : ℕ → ℕ} (ha : ∀ j, 0 < a j)
    (X : ∀ j, Table V (a j)) (hx : ∀ j, Feasible F (X j)) :
    ∃ (j b r : ℕ → ℕ) (Y : ∀ n, Table V n), Tendsto j atTop atTop ∧
      Tendsto b atTop atTop ∧ Tendsto (fun n => (a (j n):ℝ)/n) atTop (𝓝 0) ∧
      Tendsto (fun n => (r n:ℝ)/n) atTop (𝓝 0) ∧
      ∀ n, ∃ e : a (j n)*b n + r n = n, r n < a (j n) ∧ Feasible F (Y n) ∧
        (∀ v, Y n v = e ▸ diagonalPair (amplify (b n) (X (j n) v),(1 : Square (r n)))) ∧
        (∀ f : Expr V, ∀ t : ℝ, 0 ≤ t →
          badCount (eval (Y n) f) t = badCount (eval (X (j n)) f) t * b n +
            badCount (eval (fun _ : V => (1 : Square (r n))) f) t) := by
  obtain ⟨j,b,r,hj,hb,he,ha',hr⟩ := slow_repetition a ha
  choose Y hy hp hq _ using fun n =>
    copy_to (X (j n)) (hx (j n)) (b n) (r n) n (he n).1
  exact ⟨j,b,r,Y,hj,hb,ha',hr,fun n => ⟨(he n).1,(he n).2,hy n,hp n,hq n⟩⟩

variable {J : Type*} [Fintype J]

theorem pad_rate (L : J → Expr V) {X : Table V d} {Y : Table V m}
    (hd : 0 < d) (hm : 0 < m) (hz : 0 ≤ z) (k r : ℕ) (he : d*k + r = m)
    (hc : ∀ f : Expr V, badCount (eval Y f) z =
      badCount (eval X f) z * k + badCount (eval (fun _ : V => (1 : Square r)) f) z) :
    (numerator L z Y : ℝ)/m ≤
      (numerator L z X : ℝ)/d + (Fintype.card J:ℝ)*((r:ℝ)/m) := by
  have hb : numerator L z Y ≤ numerator L z X*k + Fintype.card J*r := by
    have h : numerator L z Y =
        numerator L z (fun v => diagonalPair (amplify k (X v), (1:Square r))) := by
      simp only [numerator,pair_eval,amplified_eval,pair_count _ _ hz,repeated_count _ _ hz,hc]
    rw [h,pad_charge _ _ _ _ hz]
    exact Nat.add_le_add_left (numerator_bound _ _ _) _
  have hc' : (d:ℝ)*k ≤ m := by exact_mod_cast (show d*k ≤ m by omega)
  have h₀ : (0:ℝ) < m := by positivity
  have h₁ : (0:ℝ) < d := by positivity
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hb) h₀.le).trans
  push_cast
  rw [add_div,mul_div_assoc (Fintype.card J : ℝ)]
  apply add_le_add_left
  rw [div_le_div_iff₀ h₀ h₁, mul_assoc, mul_comm (k:ℝ) (d:ℝ)]
  exact mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _)

end BoundaryDomains.Program
