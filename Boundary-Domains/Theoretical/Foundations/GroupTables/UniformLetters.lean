import Theoretical.Foundations.RankObstruction.MetricTriangle
import Theoretical.Foundations.GroupTables.UniformRepair

/-! # Uniform control for both signs of each letter after an arbitrary coefficient automorphism -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d}

open LocalRepair

theorem inverse_rank_le {M N P Q : Sq d} (hp : P*M=1) (hq : N*Q=1) :
    (P-Q).rank ≤ (M-N).rank := by
  have he : P-Q = P*(N-M)*Q := by
    rw [mul_sub,hp,sub_mul,Matrix.mul_assoc,hq,Matrix.mul_one,Matrix.one_mul]
  rw [he,rank_symm M N]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem repairAt.letter {T : G → (Sq d)ˣ} {δ : ℝ} {φ : ℂ ≃+* ℂ}
    (h : repairAt T φ ρ δ) {M : Sq d} (hm : occurs T M) :
    ∃ g, ((φ.toRingHom.mapMatrix M-ρ g).rank : ℝ) ≤ δ := by
  obtain ⟨g,hg|hg⟩ := hm
  · exact ⟨g,by rw [hg,rank_symm]; exact h g⟩
  · refine ⟨g⁻¹,?_⟩
    rw [hg,rank_symm]
    have hp : ρ g⁻¹*ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    have hq : φ.toRingHom.mapMatrix (T g : Sq d) *
          φ.toRingHom.mapMatrix ((T g)⁻¹ : (Sq d)ˣ).val = 1 := by
      rw [← map_mul,Units.mul_inv,map_one]
    exact ((Nat.cast_le (α := ℝ)).mpr (inverse_rank_le hp hq)).trans (h g)

theorem repairAt.overlap {T U : G → (Sq d)ˣ} {δ : ℝ} {φ : ℂ ≃+* ℂ}
    (ht : repairAt T φ ρ δ) (hu : repairAt U φ σ δ) (hh : joinsAt i j T U) :
    Adjacent i j ρ σ δ := by
  intro x
  have ha := ht (i x)
  rw [hh x,rank_symm] at ha
  have hb := hu (j x)
  have hm := (Nat.cast_le (α := ℝ)).mpr
    (RankCost.triangle (σ (j x)) (φ.toRingHom.mapMatrix (U (j x) : Sq d)) (ρ (i x)))
  rw [Nat.cast_add] at hm
  linarith

variable [Fintype G]

theorem mass_map (T : G → (Sq d)ˣ) (φ : ℂ ≃+* ℂ) :
    mass (mapFamily T φ) = mass T := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (φ.toRingHom.mapMatrix (T a : Sq d) * φ.toRingHom.mapMatrix (T b : Sq d) -
    φ.toRingHom.mapMatrix (T (a*b) : Sq d)).rank = ((T a : Sq d) * (T b : Sq d) -
      (T (a*b) : Sq d)).rank
  rw [← map_mul,← map_sub,coeff_rank]

theorem repairAt.direct (T : G → (Sq d)ˣ) (hT : T 1 = 1) (φ : ℂ ≃+* ℂ) {e : ℕ}
    (he : mass T ≤ e) : ∃ ρ : G →* Sq d, repairAt T φ ρ ((e:ℝ)/1) := by
  obtain ⟨π,hπ⟩ := direct_matrix (fun g => φ.toRingHom.mapMatrix (T g : Sq d))
    (by rw [hT,Units.val_one,map_one])
  refine ⟨π,fun g => ?_⟩
  rw [div_one,Nat.cast_le]
  rw [← mass_map T φ] at he
  exact (hπ g).trans he

theorem repairAt.uniform {S : Type} [Fintype S] (s : S → G) (hs : Generates s)
    (hc : Fintype.card S ≤ 40) (hn : 2 ≤ Fintype.card G)
    (T : G → (Sq d)ˣ) (φ : ℂ ≃+* ℂ) {e : ℕ} (he : mass T ≤ e) :
    ∃ ρ : G →* Sq d, repairAt T φ ρ (((242*e : ℕ):ℝ)/Fintype.card G) := by
  obtain ⟨π,hπ⟩ := repair_242 s hs hc hn (mapFamily T φ)
  refine ⟨π,fun g => ?_⟩
  have hb := (Nat.le_div_iff_mul_le Fintype.card_pos).mp (hπ g)
  rw [mass_map] at hb
  rw [le_div_iff₀ (by positivity)]
  have h := hb.trans (Nat.mul_le_mul_left 242 he)
  rw [← Nat.cast_mul,Nat.cast_le]
  exact h

end BoundaryDomains.Forms
