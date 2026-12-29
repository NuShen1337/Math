import Theoretical.Foundations.HermitianForms.Overlaps
import Mathlib.Tactic.NoncommRing

/-! # Trace identities at the three centers without a simultaneous eigenbasis -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix
open RankCost

variable {d : ℕ}

theorem resolve_mul (U : Frame d) (a b : Fin d → ℝ) :
    resolve U a * resolve U b = resolve U (fun k => a k*b k) := by
  unfold resolve
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (U : Sq d)ᴴ (U : Sq d),
    frame_cancel,Matrix.mul_one,Matrix.mul_assoc _ (diagonal _) (diagonal _),
    diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem resolve_sub (U : Frame d) (a b : Fin d → ℝ) :
    resolve U a - resolve U b = resolve U (fun k => a k-b k) := by
  unfold resolve
  rw [← sub_mul,← mul_sub,diagonal_sub]
  simp only [Complex.ofReal_sub]

theorem resolve_add (U : Frame d) (a b : Fin d → ℝ) :
    resolve U a + resolve U b = resolve U (fun k => a k+b k) := by
  unfold resolve
  rw [← add_mul,← mul_add,diagonal_add]
  simp only [Complex.ofReal_add]

theorem resolve_const (U : Frame d) (b : ℝ) :
    resolve U (fun _ => b) = (b:ℂ) • (1 : Sq d) := by
  have h : (diagonal (fun _ : Fin d => (b : ℂ))) = (b:ℂ) • (1 : Sq d) := by
    ext i j
    simp [diagonal_apply,Matrix.one_apply]
  unfold resolve
  rw [h,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,frame_back]

theorem resolve_one (U : Frame d) : resolve U (fun _ => 1) = 1 := by
  rw [resolve_const,Complex.ofReal_one,one_smul]

theorem resolve_trace (U : Frame d) (a : Fin d → ℝ) :
    (resolve U a).trace.re = ∑ i, a i := by
  rw [resolve,trace_mul_cycle,frame_cancel,Matrix.one_mul,trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem resolve_complement (U : Frame d) {a : Fin d → ℝ} (ha : ∀ i, a i < 1) :
    (1-resolve U a) * resolve U (fun k => 1/(1-a k)) = 1 ∧
    resolve U (fun k => 1/(1-a k)) * resolve U a =
      resolve U (fun k => a k/(1-a k)) := by
  constructor
  · rw [← resolve_one U,resolve_sub,resolve_mul]
    have he : (fun k => (1-a k)*(1/(1-a k))) = fun _ => (1:ℝ) := by
      funext k
      have hn : 1-a k ≠ 0 := sub_ne_zero.mpr (ha k).ne'
      field_simp
    rw [he,resolve_one]
  · rw [resolve_mul]
    congr 1
    funext k
    ring

theorem trace_pair (Y Z : Sq d) :
    ((1-Y-Y)*(1-Z-Z)).trace.re =
      (d:ℝ) - 2*Y.trace.re - 2*Z.trace.re + 4*(Y*Z).trace.re := by
  simp only [sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,trace_sub,trace_one,Fintype.card_fin,
    Complex.sub_re,Complex.natCast_re]
  ring

theorem center_expansion {A B C J K : Sq d} (hs : A+B+C=1)
    (hj : (1-B)*J=1) (hk : (1-C)*K=1) :
    center A K J = (d:ℝ) - 2*(B*K).trace.re - 2*(C*J).trace.re +
      4*((J*B)*(K*C)).trace.re := by
  have hx : A*K = 1-B*K := by
    have e : A+B=1-C := eq_sub_of_add_eq hs
    rw [← e,add_mul] at hk
    exact eq_sub_of_add_eq hk
  have hy : A*J = 1-C*J := by
    have e : A+C=1-B := eq_sub_of_add_eq (by rw [add_right_comm,hs])
    rw [← e,add_mul] at hj
    exact eq_sub_of_add_eq hj
  have he : (B*K*(C*J)).trace = (J*B*(K*C)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  unfold center
  rw [hx,hy,show 1-(1-B*K)-(1-B*K) = -(1-B*K-B*K) by abel,
    show 1-(1-C*J)-(1-C*J) = -(1-C*J-C*J) by abel,neg_mul_neg,trace_pair,he]

theorem cancel_linear {A B C K : Sq d} (hs : A+B+C=1)
    (hk : (1-C)*K=1) : (A*K).trace.re + (B*K).trace.re = d := by
  rw [← Complex.add_re,← trace_add,← add_mul,eq_sub_of_add_eq hs,hk,trace_one,
    Fintype.card_fin,Complex.natCast_re]

theorem crossing_trace {A B C I J K : Sq d} (hs : A+B+C=1)
    (hi : (1-A)*I=1) (hj : (1-B)*J=1) (hk : (1-C)*K=1) :
    center A K J + center B I K + center C J I =
      4*(((J*B)*(K*C)).trace.re+((K*C)*(I*A)).trace.re+((I*A)*(J*B)).trace.re)
       - 3*d := by
  have hs' : B+C+A=1 := by rw [add_comm _ A,← add_assoc,hs]
  have hs'' : C+A+B=1 := by rw [add_comm _ B,← add_assoc,hs']
  rw [center_expansion hs hj hk,center_expansion hs' hk hi,center_expansion hs'' hi hj]
  linarith [cancel_linear hs hk,cancel_linear hs' hi,cancel_linear hs'' hj]

theorem offdiag_three (A : Fin 3 → Sq d) :
    2 * (∑ i, ∑ j, if i = j then 0 else (A i * A j).trace.re) =
    4 * ((A 1*A 2).trace.re+(A 2*A 0).trace.re+(A 0*A 1).trace.re) := by
  simp [Fin.sum_univ_succ]
  rw [trace_mul_comm (A 0) (A 2),trace_mul_comm (A 2) (A 1),trace_mul_comm (A 1) (A 0)]
  ring

theorem mean_lt_one (U : Fin 3 → Frame d) (a : Fin 3 → Fin d → ℝ)
    (h : ∑ i, resolve (U i) (a i) = 1)
    (ha : ∀ i k, 0 < a i k) (i : Fin 3) (k : Fin d) : a i k < 1 := by
  let x := (i,k)
  have hw (j : Fin 3 × Fin d) : 0 ≤ pairWeight U x j := by
    unfold pairWeight
    split
    · exact le_rfl
    · exact Complex.normSq_nonneg _
  have h1 : 0 < ∑ j, pairWeight U x j := by rw [pair_total]; norm_num
  obtain ⟨j,hj,hj'⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hw j)).mp h1
  have h2 : 0 < ∑ j, pairWeight U x j * a j.1 j.2 := by
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hw y) (ha _ _).le)
      ⟨j,hj,mul_pos hj' (ha _ _)⟩
  rw [pair_mean U a h] at h2
  exact sub_pos.mp h2

theorem triangle_variance (U : Fin 3 → Frame d) (a : Fin 3 → Fin d → ℝ)
    (h : ∑ i, resolve (U i) (a i) = 1) (ha : ∀ i k, 0 < a i k) :
    let A := fun i => resolve (U i) (a i)
    let H := fun i => resolve (U i) (fun k => 1/(1-a i k))
    (∑ i, ∑ k, (a i k - 1/3)^2) / 512 ≤
      center (A 0) (H 2) (H 1) + center (A 1) (H 0) (H 2) + center (A 2) (H 1) (H 0) := by
  intro A H
  have hu := mean_lt_one U a h ha
  have hc (i : Fin 3) := resolve_complement (U i) (hu i)
  have he : A 0 + A 1 + A 2 = 1 := by
    change ∑ i, A i = 1 at h
    simpa [Fin.sum_univ_succ,← add_assoc] using h
  rw [crossing_trace he (hc 0).1 (hc 1).1 (hc 2).1]
  have hx := normalized_lower U a h (fun i k => (ha i k).le) hu
  rw [offdiag_three (fun i => resolve (U i) (fun k => a i k/(1-a i k)))] at hx
  have hm (i : Fin 3) : H i * A i = resolve (U i) (fun k => a i k/(1-a i k)) := (hc i).2
  simp only [← hm] at hx
  exact hx

end BoundaryDomains.Forms
