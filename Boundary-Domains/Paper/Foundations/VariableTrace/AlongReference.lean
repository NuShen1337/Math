import Paper.Foundations.VariableTrace.AlongCorners
import Statement.Inverse.Calibration.RotationData

/-! # The zeroth corner and the calibrated reference maps -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Topology Matrix Compiler Program
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m : ℕ → ℕ} {Z : ∀ i, Axes (expanded m i) (m i)}
variable (hz : ∀ i, Orthogonal (Z i)) {ω : Filter ℕ}
variable {V J : Type}

theorem compressed_polynomial (a : Axis) (X : V → Product m ω) (g : Expr V) :
    let P := insert hz a a (1 : Product m ω)
    let Y := fun v => insert hz a a (X v)
    P * polynomial Y g = insert hz a a (polynomial X g) ∧
      polynomial Y g * P = insert hz a a (polynomial X g) := by
  induction g with
  | var v => simp only [polynomial,insert_multiply,one_mul,mul_one,and_self]
  | const q =>
    simp only [polynomial,Algebra.algebraMap_eq_smul_one,Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc,one_mul,mul_one,insert_smul,and_self]
  | add g h hg hh =>
    dsimp only [polynomial] at *
    rw [mul_add,add_mul,hg.1,hg.2,hh.1,hh.2,insert_add]
    exact ⟨rfl,rfl⟩
  | mul g h hg hh =>
    dsimp only [polynomial] at *
    constructor
    · rw [← mul_assoc,hg.1,← insert_multiply hz a a a]
      conv_lhs =>
        lhs
        rw [← mul_one (polynomial X g),← insert_multiply hz a a a]
      rw [mul_assoc,hh.1]
    · rw [mul_assoc,hh.2,← insert_multiply hz a a a]
      conv_lhs =>
        rhs
        rw [← one_mul (polynomial X h),← insert_multiply hz a a a]
      rw [← mul_assoc,hg.2]
  | adj g hg =>
    dsimp only [polynomial] at *
    exact ⟨by simpa only [star_mul,insert_star,star_one] using congrArg star hg.2,
      by simpa only [star_mul,insert_star,star_one] using congrArg star hg.1⟩

theorem model_corner (hd : ∀ i, 0 < m i) (w : Ultrafilter ℕ)
    (f : J → Expr V) (X : V → Product m w)
    (hu : ∀ v, X v ∈ unitary (Product m w)) (hs : ∀ j, polynomial X (f j) = 0) :
    let P := insert hz 0 0 (1 : Product m w)
    let Y := fun v => insert hz 0 0 (X v)
    star P = P ∧ P * P = P ∧ 11 * tau (expanded m) w P = 1 ∧
      (∀ v, star (Y v) * Y v = P ∧ Y v * star (Y v) = P) ∧
      (∀ j, P * polynomial Y (f j) * P = 0) ∧
      ∀ g, 11 * tau (expanded m) w (P * polynomial Y g * P) = tau m w (polynomial X g) := by
  dsimp only
  refine ⟨by rw [insert_star,star_one],by rw [insert_multiply,one_mul],
    (trace_corner hz w 0 1).trans (tau_one hd w),?_,?_,?_⟩
  · intro v
    obtain ⟨hl,hr⟩ := Unitary.mem_iff.mp (hu v)
    rw [insert_star,insert_multiply,insert_multiply,hl,hr]
    exact ⟨rfl,rfl⟩
  · intro j
    rw [(compressed_polynomial hz 0 X (f j)).1,insert_multiply,mul_one,hs]
    have h := insert_smul hz 0 0 0 (1 : Product m w)
    simpa only [zero_smul] using h
  · intro g
    rw [(compressed_polynomial hz 0 X g).1,insert_multiply,mul_one,trace_corner]

theorem calibrated_reference {L : J → Row V} (Y : ∀ i, Decoded L (m i))
    (hy : ∀ i, Calibrated (Y i)) (a : Axis) (ω : Filter ℕ) :
    let hZ := fun i => (Y i).ortho
    ∃ R : Family (expanded m),
      (∀ i, R.val i = axisMap (Y i).axes 0 a ((Y i).reference a).val) ∧
      quotient ω R = insert hZ a 0 1 ∧
      star (quotient ω R) * quotient ω R = insert hZ 0 0 1 ∧
      quotient ω R * star (quotient ω R) = insert hZ a a 1 ∧
      ∀ X : Product m ω, quotient ω R * insert hZ 0 0 X * star (quotient ω R) =
        insert hZ a a X ∧ star (quotient ω R) * insert hZ a a X * quotient ω R =
          insert hZ 0 0 X := by
  let hZ := fun i => (Y i).ortho
  let R := entry hZ a 0 (1 : Family m)
  have he : quotient ω R = insert hZ a 0 1 := by
    rw [← map_one (quotient (m := m) ω),insert_class]
  refine ⟨R,?_,he,?_,?_,?_⟩
  · intro i
    have href : ((Y i).reference a).val = 1 := by
      rw [Decoded.reference]
      split
      · exact hy i _ rfl
      · rfl
    rw [href]
    rfl
  · rw [he]
    exact (reference_corner hZ a (1 : Product m ω)).1
  · rw [he]
    exact (reference_corner hZ a (1 : Product m ω)).2.1
  · rw [he]
    exact fun X => (reference_corner hZ a X).2.2

end BoundaryDomains.Along
