import Theoretical.Foundations.RankObstruction.Quartic

/-! # From the expanding-eigenspace estimate to two different prices for the same list -/

noncomputable section
namespace BoundaryDomains.RankCost

open Matrix

variable {d : ℕ}

theorem conjugate_quadratic (σ : ℂ ≃+* ℂ) (hs : σ smallTrace = largeTrace) (Z : Sq d) :
    σ.toRingHom.mapMatrix (quadratic smallTrace Z) =
      quadratic largeTrace (σ.toRingHom.mapMatrix Z) := by
  have he : σ.toRingHom.mapMatrix (smallTrace • Z) =
      largeTrace • (σ.toRingHom.mapMatrix Z) := by
    ext i j
    change σ (smallTrace * Z i j) = largeTrace * σ (Z i j)
    rw [map_mul,hs]
  unfold quadratic
  rw [map_add,map_sub,map_pow,map_one,he]

theorem two_expanding_ranks [NeZero d] {Z : Sq d} (hZ : Z ∈ unitary (Sq d))
    {σ : ℂ ≃+* ℂ} (hs : σ smallTrace = largeTrace) {a : ℂ}
    (ha : a ≠ 0) (he : a+a⁻¹ = largeTrace) :
    (shifted a (σ.toRingHom.mapMatrix Z)).rank + (shifted a⁻¹ (σ.toRingHom.mapMatrix Z)).rank
      ≤ d + (quartic Z).rank := by
  rw [rank_of_unitary_quartic hZ,← coeff_rank σ (quadratic smallTrace Z),
      conjugate_quadratic σ hs,factor_real ha he]
  exact sylvester _ _

theorem perturb_shift (σ : ℂ ≃+* ℂ) (a : ℂ) (Z W : Sq d) :
    (shifted a (σ.toRingHom.mapMatrix W)).rank ≤
      (shifted a (σ.toRingHom.mapMatrix Z)).rank + (Z-W).rank := by
  have ht := triangle (σ.toRingHom.mapMatrix W) (σ.toRingHom.mapMatrix Z)
    (a • (1 : Sq d))
  rw [← map_sub,coeff_rank,← neg_sub Z W,neg,add_comm] at ht
  exact ht

theorem inverse_shift {a : ℂ} (ha : a ≠ 0) {W V : Sq d} (h : V*W=1) :
    (shifted a V).rank ≤ (shifted a⁻¹ W).rank := by
  have he : shifted a V = ((-a) • V) * shifted a⁻¹ W := by
    unfold shifted
    rw [smul_mul_assoc,mul_sub,h,mul_smul_comm,mul_one,smul_sub,smul_smul,
      neg_mul,mul_inv_cancel₀ ha,neg_one_smul,neg_smul]
    abel
  rw [he]
  exact rank_mul_le_right _ _

theorem rank_charge [NeZero d] {Z W V : Sq d} {c : ℕ} (hZ : Z ∈ unitary (Sq d))
    (h : V*W = 1) (hW : ExpansionBound W c) (hV : ExpansionBound V c) :
    d ≤ (quartic Z).rank + 2*(Z-W).rank + 2*c := by
  obtain ⟨σ,hs⟩ := trace_change
  obtain ⟨a,ha,he⟩ := expanding_root
  have h0 : a ≠ 0 := by intro h; norm_num [h] at ha
  have h1 := two_expanding_ranks hZ hs h0 he
  have h2 := perturb_shift σ a Z W
  have h3 := perturb_shift σ a⁻¹ Z W
  have h4 := hW σ a ha.le
  have h5 := hV σ a ha.le
  have h6 := inverse_shift h0 (W := σ.toRingHom.mapMatrix W)
    (V := σ.toRingHom.mapMatrix V) (by rw [← map_mul,h,map_one])
  omega

theorem weighted_charge [NeZero d] {Z W V : Sq d} {J R : ℕ} (hZ : Z ∈ unitary (Sq d))
    (h : V*W = 1) (hW : ExpansionBound W (J*R)) (hV : ExpansionBound V (J*R)) :
    d ≤ 2*J*R + 2*(Z-W).rank + (quartic Z).rank := by
  rw [mul_assoc]
  have := rank_charge hZ h hW hV
  omega

theorem unweighted_charge [NeZero d] {Z W V : Sq d} {J R N : ℕ}
    (hZ : Z ∈ unitary (Sq d)) (h : V*W = 1) (hj : 242*J ≤ N)
    (hW : ExpansionBound W (242*J*R/N)) (hV : ExpansionBound V (242*J*R/N)) :
    d ≤ 2*(R+(Z-W).rank+(quartic Z).rank) := by
  have hc : 242*J*R/N ≤ R := Nat.div_le_of_le_mul (Nat.mul_le_mul_right R hj)
  have := rank_charge hZ h hW hV
  omega

theorem identity_attains (d J : ℕ) :
    2*J*0 + 2*((1 : Sq d)-1).rank + (quartic (1 : Sq d)).rank = d := by
  have he : quartic (1 : Sq d) = -1 := by unfold quartic; simp
  rw [he,neg,rank_one]
  simp

end BoundaryDomains.RankCost
