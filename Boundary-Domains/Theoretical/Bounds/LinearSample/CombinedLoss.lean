import Theoretical.Bounds.LinearSample.VectorSample
import Theoretical.Bounds.LocalMaps.TransferLength
import Theoretical.Bounds.LinearSample.PosteriorDisagreement
import Theoretical.Bounds.LinearSample.IncidentBudget

/-! # Loss of selected directions under a positive rule -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

theorem word_count (B : Type) [Fintype B] {α : ℝ} (f : E → Word B → ℝ)
    (W : E → Weight B) (h : (∑ e, m*moment (W e) (f e)) ≤ (Fintype.card (Word B):ℝ)*α) :
    ∃ x, m*(∑ e, W e x*f e x) ≤ α := by
  rw [← Finset.mul_sum] at h
  unfold moment at h
  rw [Finset.sum_comm,Finset.mul_sum] at h
  by_contra! hbad
  have ht := sum_lt_sum_of_nonempty
    (show (univ : Finset (Word B)).Nonempty from univ_nonempty)
    (fun x _ => hbad x)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  exact not_lt_of_ge h ht

theorem insert_budget (hW : ∀ e x, 0 < W e x) (hn : ∀ x, ∑ e, W e x = 1)
    (hK : K = Fintype.card E) [Nonempty E] (hd : degreeLimit l r Δ) (hΔ : 0 < Δ) :
    4 * (16*(∑ i, excess (W i) (weightsAt l r W (l i))) +
      16*(∑ i, excess (W i) (weightsAt l r W (r i))) +
      (320*Fintype.card (Word A) + 32*(1/(K:ℝ))*(∑ i, excess (W i) (fun _ => 1)))) ≤
      (Fintype.card (Word A):ℝ)*(128*log Δ + 1664) := by
  have hk' : 0 < K := hK.symm ▸ Fintype.card_pos
  have hl := incident_budget (l:=l) (r:=r) (j:=l) hW hn (fun _ => Or.inl rfl) hd.1 hΔ
  have hr := incident_budget (l:=l) (r:=r) (j:=r) hW hn (fun _ => Or.inr rfl) hd.2 hΔ
  have ha := mul_le_mul_of_nonneg_left (uniform_budget hW hn)
    (show 0 ≤ 1/(K:ℝ) by positivity)
  rw [← hK,← mul_assoc,div_mul_cancel₀ _ (by positivity : (K:ℝ) ≠ 0),one_mul] at ha
  linarith only [hl,hr,ha]

theorem edgewise_loss (hm : 0 < m) (hK : 0 < K) (hq : energy q = 1)
    {w p u : Weight (Grid m k K)} (hw : ∀ z, 0 < w z) (hp : ∀ z, 0 < p z)
    (hu : ∀ z, 0 < u z) :
    m*moment w (fun x => loss (sample p x) (sample u x) q) ≤
      4*(16*excess w p+16*excess w u+(320*mass w+32*(1/(K:ℝ))*excess w (fun _ => 1))) := by
  refine (mul_le_mul_of_nonneg_left
    (moment_le hw fun x => loss_transfer (sample p x) (sample u x) (sample w x) hq)
    (Nat.cast_nonneg m)).trans ?_
  rw [moment_scale,moment_add,moment_add]
  linarith only [sample_disagreement hm hw hp,sample_disagreement hm hw hu,
    sample_bound hm hK hq hw]

theorem total_error (hm : 0 < m) (hK : K = Fintype.card E) [Nonempty E]
    (hd : degreeLimit l r Δ) (hΔ : 0 < Δ) (q : E → Block ℝ k 1) (hq : ∀ e, energy (q e) = 1)
    {W : E → Weight (Grid m k K)} (hW : ∀ e x, 0 < W e x) (hn : ∀ x, ∑ e, W e x = 1) :
    (∑ e, m*moment (W e) (fun x => loss (sample (weightsAt l r W (l e)) x)
      (sample (weightsAt l r W (r e)) x) (q e))) ≤
      (∑ e, mass (W e))*(128*log Δ + 1664) := by
  have hk := Fintype.card_pos (α:=E)
  have hk' : 0 < K := by omega
  refine (sum_le_sum fun e _ => edgewise_loss hm hk' (hq e) (hW e)
    (weights_positive hW l r _) (weights_positive hW l r _)).trans ?_
  simp only [← Finset.mul_sum,sum_add_distrib,mass_sum hn]
  exact insert_budget hW hn hK hd hΔ

theorem small_sample (hm : 0 < m) (hK : K = Fintype.card E) [Nonempty E]
    (hd : degreeLimit l r Δ) (hΔ : 0 < Δ) (q : E → Block ℝ k 1) (hq : ∀ e, energy (q e) = 1)
    {W : E → Weight (Grid m k K)} (hW : ∀ e x, 0 < W e x) (hn : ∀ x, ∑ e, W e x = 1) :
    ∃ x, m*(∑ e, W e x*loss (sample (weightsAt l r W (l e)) x)
      (sample (weightsAt l r W (r e)) x) (q e)) ≤ 128*log Δ + 1664 := by
  have h := total_error hm hK hd hΔ q hq hW hn
  rw [mass_sum hn] at h
  exact word_count (Grid m k K) _ W h

end BoundaryDomains.Bounds.Local
