import Theoretical.Foundations.Packing.CyclePlane
import Theoretical.Foundations.Packing.CyclePath
import Theoretical.Foundations.Tables.DirectSum

/-! # All three ranges of the finite-order optimum on every odd cycle -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix
open scoped Matrix.Norms.L2Operator

variable {k d : ℕ} {z : ℝ} {F : Coeff}

theorem independent_fits (F : Coeff) (k d : ℕ) (hz : 0 ≤ z) :
    Fits F (edges k) z (independent k d) := by
  constructor
  · rintro (i|j)
    · exact projection_zero d
    · exact projection_one d
  · rintro (i|j) a b
    · exact F.zero
    · exact admits_one_matrix F a b
  · rintro (i|j) (l|m) h <;> simp_all [edges,independent]

theorem independent_bound (F : Coeff) (k d : ℕ) (hz : 0 ≤ z) :
    k*d ≤ peakRank F (edges k) z d := by
  have h := (independent_fits F k d hz).le_peakRank
  simpa [totalRank,Fintype.sum_sum_type,independent] using h

theorem first_plateau (F : Coeff) (k d : ℕ) (hz : 0 ≤ z) (hl : z < jump k) :
    peakRank F (edges k) z d = k*d := by
  refine le_antisymm ?_ (independent_bound F k d hz)
  obtain ⟨P,hP,hv⟩ := peakRank_attained F (edges k) d hz
  rw [← hv,totalRank,Fintype.sum_sum_type]
  apply below_jump (fun i => P (.inl i)) (fun j => P (.inr j))
    (fun _ => hP.proj _) (fun _ => hP.proj _) _ (hP.edge _ _ ⟨rfl,rfl⟩) hl
  intro j
  exact ⟨hP.edge _ _ (Or.inl rfl),hP.edge _ _ (Or.inr rfl)⟩

theorem double_bound (A : Fin (k+1) → ℕ) (B : Fin k → ℕ)
    (he : ∀ j : Fin k, B j+A j.castSucc ≤ d ∧ B j+A j.succ ≤ d)
    (hc : A 0 + A (Fin.last k) ≤ d) :
    2*((∑ i, A i)+(∑ j, B j)) ≤ (2*k+1)*d := by
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (he i).1)
  have hr := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (he i).2)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at hl hr
  have h1 := Fin.sum_univ_castSucc A
  have h2 := Fin.sum_univ_succ A
  rw [add_mul,mul_assoc,one_mul]
  omega

theorem cycle_upper (F : Coeff) (k d : ℕ) (hz : 0 ≤ z) (hl : z < 1) :
    peakRank F (edges k) z d ≤ (2*k+1)*d/2 := by
  obtain ⟨P,hP,hv⟩ := peakRank_attained F (edges k) d hz
  rw [← hv,totalRank,Fintype.sum_sum_type]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [Nat.mul_comm _ 2]
  apply double_bound (fun i => (P (.inl i)).rank) (fun j => (P (.inr j)).rank)
    _ (hP.edge_rank ⟨rfl,rfl⟩ hl)
  intro j
  exact ⟨hP.edge_rank (Or.inl rfl) hl,hP.edge_rank (Or.inr rfl) hl⟩

theorem cycle_lower (hF : F = .real ∨ F = .complex) (k d : ℕ) (hz : jump k ≤ z) :
    (2*k+1)*d/2 ≤ peakRank F (edges k) z d := by
  have hz0 := (jump_positive _).le.trans hz
  have ht : 2*k+1 ≤ peakRank F (edges k) z 2 := by
    have h := ((plane_fits hF k).widen hz).le_peakRank
    have hs : totalRank (plane k) = 2*k+1 := by
      simp only [totalRank,plane_rank,Finset.sum_const,Finset.card_univ,
        Fintype.card_sum,Fintype.card_fin,smul_eq_mul,mul_one]
      omega
    rwa [hs] at h
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have ha := independent_bound F k 1 hz0
    rw [Nat.mul_one] at ha ⊢
    omega
  | more d ih _ =>
    have hr := peakRank_superadditive F (edges k) hz0 d 2
    rw [Nat.mul_add (2*k+1)]
    omega

theorem odd_cycle (hF : F = .real ∨ F = .complex) (k d : ℕ)
    (hd : 0 < d) (hz : 0 ≤ z) :
    optimum F (edges k) d z =
      if z < jump k then (k:ℝ)
      else if z < 1 then (↑((2*k+1)*d/2 : ℕ) : ℝ)/d else (2*(k:ℝ)+1) := by
  split
  · rename_i h
    rw [optimum_eq_peakRank F _ _ hz,first_plateau F k d hz h,
      Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  · rename_i h
    split
    · rename_i hl
      rw [optimum_eq_peakRank F _ _ hz,le_antisymm (cycle_upper F k d hz hl)
        (cycle_lower hF k d (not_lt.mp h))]
    · rename_i hl
      rw [all_one F _ hd (not_lt.mp hl),Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      push_cast
      ring

/-- The low-error score is constant at every order, over all four fields. -/
theorem plateau (F : Coeff) (k d : ℕ) (hd : 0 < d) (hz : 0 ≤ z) (hl : z < jump k) :
    optimum F (edges k) d z = k := by
  rw [optimum_eq_peakRank F _ _ hz, first_plateau F k d hz hl,
    Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]

theorem endpoints (F : Coeff) (k : ℕ) :
    strict F (edges k) = k ∧ soft F (edges k) = k := by
  have lo : (k:ℝ) ≤ strict F (edges k) := by
    have h := (independent_fits F k 1 (le_refl 0)).le_envelope Nat.one_pos
    simpa [strict,score,totalRank,Fintype.sum_sum_type,independent] using h
  have pos := jump_positive k
  have hi : soft F (edges k) ≤ k := by
    refine (soft_le_envelope F (edges k) (show 0 < jump k/2 by linarith)).trans ?_
    apply envelope_le (by linarith)
    intro d hd P hP
    exact hP.le_optimum.trans (plateau F k d hd (by linarith) (by linarith)).le
  have mid := strict_le_soft F (edges k)
  exact ⟨le_antisymm (mid.trans hi) lo, le_antisymm hi (lo.trans mid)⟩

theorem pentagon (F : Coeff) :
    strict F (edges 2) = 2 ∧ soft F (edges 2) = 2 := by
  simpa using endpoints F 2

end BoundaryDomains.Cycle
