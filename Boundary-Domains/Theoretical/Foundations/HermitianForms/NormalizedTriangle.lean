import Theoretical.Foundations.HermitianForms.PairEnergy

/-! # The triangle bound for a normalized triple of positive matrices -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix
open scoped ComplexOrder
open RankCost

variable {d : ℕ}

theorem variance_sum (X Y Z : Sq d) (hs : X+Y+Z=0) :
    trSquare (Y-X)+trSquare (Z-Y)+trSquare (X-Z) =
      3*(trSquare X+trSquare Y+trSquare Z) := by
  let T := X*X+Y*Y+Z*Z
  have he : (Y-X)*(Y-X)+(Z-Y)*(Z-Y)+(X-Z)*(X-Z)+(X+Y+Z)*(X+Y+Z) =
      T+T+T := by
    unfold T
    noncomm_ring
  rw [hs,zero_mul,add_zero] at he
  have hh := congrArg (fun M : Sq d => M.trace.re) he
  simp only [T,trace_add,Complex.add_re] at hh
  unfold trSquare
  linarith

theorem scaled_variance (U : Frame d) (a : Fin d → ℝ) :
    trSquare (resolve U a - (↑(1/3:ℝ) : ℂ) • (1 : Sq d)) = ∑ k, (a k-1/3)^2 := by
  rw [← resolve_const U,trSquare,resolve_sub,resolve_mul,resolve_trace]
  simp only [sq]

theorem normalized_distances (U : Fin 3 → Frame d) (a : Fin 3 → Fin d → ℝ)
    (hs : ∑ i, resolve (U i) (a i) = 1) :
    let A := fun i => resolve (U i) (a i)
    trSquare (A 1-A 0) + trSquare (A 2-A 1) + trSquare (A 0-A 2) =
      3*(∑ i, ∑ k, (a i k-1/3)^2) := by
  intro A
  let M := (↑(1/3:ℝ) : ℂ) • (1 : Sq d)
  have hm : M+M+M = 1 := by
    unfold M
    rw [← add_smul,← add_smul]
    norm_num
  have h : A 0 + A 1 + A 2 = 1 := by
    change ∑ i, A i = 1 at hs
    simpa [Fin.sum_univ_succ,← add_assoc] using hs
  have hc : A 0 - M + (A 1 - M) + (A 2 - M) = 0 := by
    rw [show A 0 - M + (A 1 - M) + (A 2 - M) = A 0 + A 1 + A 2 - (M+M+M) by abel,
      h,hm,sub_self]
  have hw := variance_sum _ _ _ hc
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hw
  have hx (i : Fin 3) : trSquare (A i-M) = ∑ k, (a i k-1/3)^2 := scaled_variance _ _
  rw [hx,hx,hx] at hw
  rw [hw,Fin.sum_univ_three,add_assoc]

theorem third_inverse {A B : Sq d} (U : Frame d) {a : Fin d → ℝ}
    (ha : ∀ i, a i < 1) (h : A+B+resolve U a=1) :
    (A+B)⁻¹ = resolve U (fun k => 1/(1-a k)) := by
  rw [eq_sub_of_add_eq h]
  exact inv_eq_right_inv (resolve_complement U ha).1

theorem triangle_resolved (U : Fin 3 → Frame d) (a : Fin 3 → Fin d → ℝ)
    (hs : ∑ i, resolve (U i) (a i) = 1)
    (ha : ∀ i k, 0 < a i k) (hp : ∀ i, (resolve (U i) (a i)).PosSemidef) :
    let A := fun i => resolve (U i) (a i)
    (energy (A 0) (A 1) + energy (A 1) (A 2) + energy (A 2) (A 0))/23040 ≤
      cross (A 0) (A 1) (A 2) + cross (A 1) (A 2) (A 0) + cross (A 2) (A 0) (A 1) := by
  intro A
  have hu := mean_lt_one U a hs ha
  have he : A 0 + A 1 + A 2 = 1 := by
    change ∑ i, A i = 1 at hs
    simpa [Fin.sum_univ_succ,← add_assoc] using hs
  have he' : A 1 + A 2 + A 0 = 1 := by rw [add_comm _ (A 0),← add_assoc,he]
  have he'' : A 2 + A 0 + A 1 = 1 := by rw [add_comm _ (A 1),← add_assoc,he']
  have h0 := third_inverse (U 0) (hu 0) he'
  have h1 := third_inverse (U 1) (hu 1) he''
  have h2 := third_inverse (U 2) (hu 2) he
  unfold cross energy
  rw [add_comm (A 0) (A 2),add_comm (A 1) (A 0),add_comm (A 2) (A 1),h0,h1,h2]
  refine triangle_bound (triangle_variance U a hs ha) ?_
  have hp0 := pair_energy (hp 1) (hp 2) (U 0) (hu 0) he'
  have hp1 := pair_energy (hp 2) (hp 0) (U 1) (hu 1) he''
  have hp2 := pair_energy (hp 0) (hp 1) (U 2) (hu 2) he
  have hD := normalized_distances U a hs
  dsimp only [A] at *
  rw [Fin.sum_univ_three] at hD ⊢
  linarith

theorem triangle_normalized {A B C : Sq d}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) (h : A+B+C=1) :
    (energy A B + energy B C + energy C A)/23040 ≤
      cross A B C + cross B C A + cross C A B := by
  let T := ![A,B,C]
  have hp (i : Fin 3) : (T i).PosDef := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  let U (i : Fin 3) : Frame d := (hp i).1.eigenvectorUnitary
  let a (i : Fin 3) := (hp i).1.eigenvalues
  have hr (i : Fin 3) : resolve (U i) (a i) = T i := (hp i).1.spectral_theorem.symm
  have hs : ∑ i, resolve (U i) (a i) = 1 := by
    rw [Fin.sum_univ_three,hr,hr,hr]
    exact h
  have ht := triangle_resolved U a hs (fun i k => (hp i).eigenvalues_pos k)
    (fun i => by rw [hr]; exact (hp i).posSemidef)
  simp only [hr] at ht
  exact ht

end BoundaryDomains.Forms
