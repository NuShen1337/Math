import Statement.Bounds.Geometry.Definitions
import Theoretical.Foundations.Tables.Compactness

/-! # The real Frobenius pairing on real or complex blocks -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {K : Type} [RCLike K] {m n : ℕ}

theorem pair_comm (A B : Block K m n) : pair A B = pair B A := by
  unfold pair
  have h := congrArg RCLike.re (Matrix.trace_conjTranspose (Aᴴ * B))
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  simpa using h.symm

theorem pair_add (A B C : Block K m n) : pair A (B+C) = pair A B + pair A C := by
  simp [pair,Matrix.mul_add]

theorem pair_sub (A B C : Block K m n) : pair A (B-C) = pair A B - pair A C := by
  simp [pair,Matrix.mul_sub]

theorem pair_smul (A B : Block K m n) (t : ℝ) : pair A (t • B) = t * pair A B := by
  simp [pair,Matrix.mul_smul, RCLike.real_smul_eq_coe_mul]

theorem pair_sum {ι : Type*} (s : Finset ι) (A : Block K m n) (B : ι → Block K m n) :
    pair A (∑ i ∈ s, B i) = ∑ i ∈ s, pair A (B i) := by
  simp [pair, Matrix.mul_sum, trace_sum]

theorem energy_expand (A B : Block K m n) (t : ℝ) :
    energy (A + t • B) = energy A + t * (2 * pair A B + t * energy B) := by
  unfold energy
  rw [pair_add, pair_smul, pair_comm _ A, pair_comm _ B, pair_add, pair_add,
    pair_smul, pair_smul,pair_comm B A]
  ring

theorem energy_entries (A : Block K m n) :
    energy A = ∑ j, ∑ i, ‖A i j‖^2 := by
  simp [energy,pair, Matrix.trace, Matrix.mul_apply, RCLike.conj_mul, RCLike.re_ofReal_pow]

theorem energy_nonneg (A : Block K m n) : 0 ≤ energy A := by
  rw [energy_entries]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero (A : Block K m n) : energy A = 0 ↔ A = 0 := by
  rw [energy_entries]
  constructor
  · intro h
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun i _ => sq_nonneg ‖A i j‖)).mp h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg ‖A i j‖)).mp (he j (Finset.mem_univ _)) i (Finset.mem_univ _)
    simpa using hij
  · intro h
    simp [h]

theorem pair_continuous :
    Continuous (fun x : Block K m n × Block K m n => pair x.1 x.2) :=
  RCLike.continuous_re.comp (continuous_fst.matrix_conjTranspose.matrix_mul
    continuous_snd).matrix_trace

theorem energy_continuous : Continuous (energy (K := K) (m := m) (n := n)) := by
  have hd : Continuous (fun A : Block K m n => (A,A)) := continuous_id.prodMk continuous_id
  have hp := (pair_continuous (K := K) (m := m) (n := n)).comp hd
  exact hp.congr (fun _ => rfl)

variable {P Q : Block K m m}

theorem complement (hp : IsProjection P) : IsProjection (1-P) :=
  ⟨by rw [conjTranspose_sub,conjTranspose_one,hp.hermitian],
   by rw [Matrix.sub_mul,Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp.idem,
      sub_self,sub_zero]⟩

theorem projection_energy (hp : IsProjection P) : energy P = P.rank := by
  rw [energy,pair,hp.hermitian,hp.idem,hp.trace_eq_rank]
  simp

theorem overlap (hp : IsProjection P) (hq : IsProjection Q) :
    energy (P*Q) = pair P Q := by
  unfold energy pair
  rw [conjTranspose_mul,hp.hermitian,hq.hermitian,
      Matrix.mul_assoc, ← Matrix.mul_assoc P, hp.idem, trace_mul_comm,
      Matrix.mul_assoc, hq.idem]

theorem overlap_nonneg (hp : IsProjection P) (hq : IsProjection Q) : 0 ≤ pair P Q :=
  (overlap hp hq) ▸ energy_nonneg _

theorem overlap_le (hp : IsProjection P) (hq : IsProjection Q) :
    pair P Q ≤ P.rank := by
  have h := overlap_nonneg hp (complement hq)
  rw [pair_sub, pair, hp.hermitian, Matrix.mul_one, hp.trace_eq_rank] at h
  simpa using sub_nonneg.mp h

theorem overlap_lower (hp : IsProjection P) (hq : IsProjection Q) :
    (P.rank : ℝ) + Q.rank - m ≤ pair P Q := by
  have h := overlap_nonneg (complement hp) (complement hq)
  have h1 (T : Block K m m) (ht : IsProjection T) : pair T 1 = T.rank := by
    rw [pair, ht.hermitian,Matrix.mul_one,ht.trace_eq_rank]
    simp
  rw [pair_sub,pair_comm _ 1,pair_sub,pair_comm _ Q,pair_sub,h1 Q hq,
    pair_comm 1 P,h1 P hp,pair_comm Q P] at h
  have he : pair (1 : Block K m m) 1 = m := by simp [pair]
  linarith

theorem trace_overlap (hp : IsProjection P) (hq : IsProjection Q) :
    (P*Q).trace = (pair P Q : K) := by
  have h := Matrix.trace_conjTranspose (P*Q)
  rw [conjTranspose_mul,hp.hermitian,hq.hermitian,trace_mul_comm] at h
  have hi := congrArg RCLike.im h
  simp at hi
  apply RCLike.ext
  · simp [pair,hp.hermitian]
  · rw [RCLike.ofReal_im]
    linarith

end BoundaryDomains.Bounds
