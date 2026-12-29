import Paper.Inverse.FieldCounts.StrictComparison

/-! # Equality forces every representative control clique to be full -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

open Factor Program

theorem marks_full (h : Fits F (setup L).control 0 P) (hz : globalLoss L P = 0)
    (b : Label L) : totalRank (P ∘ (setup L).layout.label b) = d := by
  have hb : markLost (setup L).layout P b ≤ globalLoss L P :=
    Finset.single_le_sum (f := markLost (setup L).layout P) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  have hc := mark_cap (layout_fits h) (by norm_num) b
  rw [hz,markLost] at hb
  omega

theorem charge_zero (f : J → Expr V) (h : ∀ j, ∀ {n : ℕ} (X : Table V n),
    (L j).value X = eval X (f j)) (hu : ∀ n, 0 < n → price F f n 0 = 1)
    {X : Table J d} (hp : Fits F (sharpEdge L) 0 (Sum.elim P X))
    (hd : 0 < d) (hm : 11 ∣ d)
    (hs : (globalQuota L:ℝ) - 1 ≤ score (Sum.elim P X ∘ globalName L)) :
    globalLoss L P = 0 := by
  obtain ⟨k,rfl⟩ := hm
  have hk : 0 < k := Nat.pos_of_mul_pos_left hd
  have hr := global_read_charge f hp (fun j => h j) hk
  rw [hu _ (Nat.mul_pos hk (copies_pos F))] at hr
  by_contra hn
  have hc := Nat.sub_pos_of_lt (remaining_weight J)
  have hl := Nat.pos_of_ne_zero hn
  have hv : 0 < (((primaryWeight J-11*(2^53*Fintype.card J))*globalLoss L P:ℕ):ℝ)/(11*k) :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos hc hl)) (by positivity)
  linarith

theorem exact_control (f : J → Expr V) (h : ∀ j, ∀ {n : ℕ} (X : Table V n),
    (L j).value X = eval X (f j)) (hu : ∀ n, 0 < n → price F f n 0 = 1)
    {X : Table J d} (hp : Fits F (sharpEdge L) 0 (Sum.elim P X))
    (hd : 0 < d) (hs : (globalQuota L:ℝ) - 1 ≤ score (Sum.elim P X ∘ globalName L)) :
    ∀ b, totalRank (P ∘ (setup L).layout.label b) = d := by
  let Q i := amplify 11 (P i)
  let Y j := amplify 11 (X j)
  have he : Sum.elim Q Y = fun i => amplify 11 (Sum.elim P X i) := by
    funext i
    cases i <;> rfl
  have ht : Fits F (sharpEdge L) 0 (Sum.elim Q Y) := by rw [he]; exact hp.amplified _
  have hv : score (Sum.elim Q Y ∘ globalName L) = score (Sum.elim P X ∘ globalName L) := by
    rw [he]
    exact amplify_score (copy_fits hp (globalName L)) (by decide : 0 < 11)
  have hz := charge_zero f h hu ht (by positivity) (dvd_mul_left _ _) (hs.trans_eq hv.symm)
  rw [scaled_global_loss (P := P) (k := 11) rfl (fun i => amplify_rank _ (hp.proj (.inl i)))] at hz
  exact marks_full (sharp_control hp) (by omega)

end BoundaryDomains.Compiler
