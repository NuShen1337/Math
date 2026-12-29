import Theoretical.Foundations.Corners.CornerLift
import Theoretical.Foundations.Costs.SupportBasis

/-! # Reading a table in its own physical dimension -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {K : Type} [RCLike K] {d m : ℕ}
  {F : Coeff} {G : V → V → Prop} {z r : ℝ}

theorem frame_contraction {A : Block K d m} (ha : Aᴴ * A = 1) :
    ‖A‖ ≤ 1 := by
  have hu : IsProjection (1 : Block K m m) := ⟨by simp,by simp⟩
  have he := l2_opNorm_conjTranspose_mul_self A
  rw [ha] at he
  nlinarith [hu.norm_le_one]

theorem corner_identity {A : Block K d m} {E X Y : Block K d d}
    (ha : A * Aᴴ = E) (hy : E * Y = Y) :
    (Aᴴ * X * A) * (Aᴴ * Y * A) = Aᴴ * (X * Y) * A := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ A Aᴴ,ha,
    Matrix.mul_assoc _ E Y,hy,Matrix.mul_assoc Aᴴ X Y]

theorem corner_projection {A : Block K d m} {E X : Block K d d}
    (ha : A * Aᴴ = E) (hx : IsProjection X) (hs : E * X = X) :
    IsProjection (Aᴴ * X * A) ∧ (Aᴴ * X * A).rank = X.rank := by
  have hu : IsProjection (Aᴴ * X * A) := by
    constructor
    · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hx.hermitian,
        Matrix.mul_assoc]
    · rw [corner_identity ha hs,hx.idem]
  have h := hu.trace_eq_rank
  rw [trace_mul_comm,← Matrix.mul_assoc,ha,hs,hx.trace_eq_rank] at h
  exact ⟨hu,Nat.cast_injective (R := K) h.symm⟩

theorem frame_squeeze {A : Block K d m} (ha : Aᴴ * A = 1) (X : Block K d d) :
    ‖Aᴴ * X * A‖ ≤ ‖X‖ := by
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (frame_contraction ha)).trans ?_)
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (by rw [l2_opNorm_conjTranspose]; exact frame_contraction ha))

variable {E : Square d} {P : Table V d}

/-- A support of rank zero has a valid empty coordinate frame as well. -/
theorem corner_read (he : IsProjection E) (hp : Fits F G z P) (hs : ∀ i, E*P i = P i) :
    ∃ Q : Table V E.rank, Fits .complex G z Q ∧ ∀ i, (Q i).rank = (P i).rank := by
  obtain ⟨A,ha,hA⟩ := he.basis
  have h (i) := corner_projection hA (hp.proj i) (hs i)
  refine ⟨fun i => Aᴴ * P i * A,⟨fun i => (h i).1,fun _ _ _ => trivial,?_⟩,fun i => (h i).2⟩
  intro u v huv
  rw [corner_identity hA (hs v)]
  exact (frame_squeeze ha _).trans (hp.edge _ _ huv)

/-- Round each image to its support and use the very same coordinates
for all vertices. The bounds involve only r and the old edge threshold. -/
theorem corner_compression (he : IsProjection E) (hp : Fits F G z P)
    (hle : ∀ i, ‖(1-E)*P i‖ ≤ r) (hr : r < 1) :
    ∃ Q : Table V E.rank, Fits .complex G ((z+r^2)/(1-r^2)) Q ∧
      ∀ i, (Q i).rank = (P i).rank := by
  choose A X ha hrank heq hX hA hb using
    fun i => project_to_corner he (hp.proj i) (hle i) hr
  have hfit : Fits .complex G ((z+r^2)/(1-r^2)) A := by
    refine ⟨ha,fun _ _ _ => trivial,?_⟩
    intro u v huv
    exact corner_cross he (hp.proj u) (hle u) (hle v) hr (hp.edge u v huv)
      (hX u) (hX v) (hA u) (hA v) (ha u) (hb u) (hb v)
  obtain ⟨Q,hq,h⟩ := corner_read he hfit heq
  exact ⟨Q,hq,fun i => (h i).trans (hrank i)⟩

variable [Fintype V]

theorem rank_le_envelope (hp : Fits F G z P) :
    (totalRank P : ℝ) ≤ envelope F G z * d := by
  rcases Nat.eq_zero_or_pos d with h|hd
  · have hzero : totalRank P = 0 := Nat.eq_zero_of_le_zero
      ((totalRank_le P).trans_eq (by rw [h,mul_zero]))
    simp [h,hzero]
  exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mp (hp.le_envelope hd)

/-- Read the total rank with the support rank as denominator before
returning to the original dimension. -/
theorem corner_bound (he : IsProjection E) (hp : Fits F G z P)
    (hle : ∀ i, ‖(1-E)*P i‖ ≤ r) (hr : r < 1) :
    (totalRank P : ℝ) ≤ envelope .complex G ((z+r^2)/(1-r^2)) * E.rank := by
  obtain ⟨Q,hq,h⟩ := corner_compression he hp hle hr
  have hh : totalRank Q = totalRank P := Finset.sum_congr rfl fun i _ => h i
  rw [← hh]
  exact rank_le_envelope hq

theorem same_radius_bound (he : IsProjection E) (hp : Fits F G z P)
    (hle : ∀ i, ‖(1-E)*P i‖ ≤ z) (hz : 0 ≤ z) (hr : z < 1) :
    (totalRank P : ℝ) ≤ envelope .complex G (z/(1-z)) * E.rank := by
  have heq : (z+z^2)/(1-z^2) = z/(1-z) := by
    have h₁ : 0 < 1-z := by linarith
    have h₂ : 0 < 1-z^2 := by nlinarith
    field_simp
    ring
  rw [← heq]
  exact corner_bound he hp hle hr

end BoundaryDomains
