import Theoretical.Foundations.GroupActions.GroupProjection
import Mathlib.GroupTheory.Index

/-! # Central commutators and the exceptional subgroup -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X Y : Type} [Group X] [Group Y]

variable {ρ : G →* Sq d} {i : X →* G} {j : Y →* G} {c : Y → X →* G}

theorem proper_fraction [Fintype Y] {p m : ℕ} (hp : Nat.Prime p)
    (hn : Fintype.card Y = p^m) {S : Subgroup Y} (hs : S ≠ ⊤) :
    p * Nat.card S ≤ Fintype.card Y := by
  have hd := S.index_dvd_card
  rw [Nat.card_eq_fintype_card,hn] at hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : S.index ≠ 1 := mt Subgroup.index_eq_one.mp hs
  have hx : 0 < k := Nat.pos_of_ne_zero (by intro he; rw [he,pow_zero] at hk; exact hne hk)
  have hi : p ≤ S.index := by
    rw [hk]
    exact le_self_pow₀ hp.one_le hx.ne'
  rw [← Nat.card_eq_fintype_card,← S.index_mul_card]
  exact Nat.mul_le_mul_right _ hi

theorem CentralPair.exceptional (hc : CentralPair i j c) (ρ : G →* Sq d) (A : Sq d) :
    ∃ S : Subgroup Y, ∀ y, y ∈ S ↔ Invariant (ρ.comp (c y)) A := by
  have ho (x : X) : c 1 x = 1 := by
    have he := hc.distrib 1 1 x
    rw [one_mul] at he
    exact (mul_left_cancel (show c 1 x * c 1 x = c 1 x * 1 by rw [← he,mul_one]))
  let S : Subgroup Y := {
    carrier := {y | Invariant (ρ.comp (c y)) A}
    one_mem' := by
      intro x
      simp [ho,pull]
    mul_mem' := by
      intro a b ha hb x
      change Invariant (ρ.comp (c a)) A at ha
      change Invariant (ρ.comp (c b)) A at hb
      have he : pull (ρ (c a x)) A = A := ha x
      rw [MonoidHom.comp_apply,hc.distrib,map_mul,pull_mul,he]
      exact hb x
    inv_mem' := by
      intro a ha x
      have he : pull (ρ (c a x)) A = A := ha x
      have hi : c a⁻¹ x = (c a x)⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← hc.distrib,mul_inv_cancel,ho]
      rw [MonoidHom.comp_apply,hi]
      exact invariant_inverse he }
  exact ⟨S,fun y => Iff.rfl⟩

theorem CentralPair.translate (hc : CentralPair i j c) {A : Sq d}
    (ha : Invariant (ρ.comp i) A) (x : X) (y : Y) :
    pull (ρ (i x)) (pull (ρ (j y)) A) =
      pull (ρ (j y)) (pull (ρ (c y x)) A) := by
  have he : pull (ρ (i x)) A = A := ha x
  rw [← pull_mul,← map_mul,hc.swap,mul_assoc]
  rw [← hc.central y x (j y),map_mul,pull_mul,he,map_mul,pull_mul]

theorem CentralPair.average_translate [Fintype X] (hc : CentralPair i j c) {A : Sq d}
    (ha : Invariant (ρ.comp i) A) (y : Y) :
    average (ρ.comp i) (pull (ρ (j y)) A) =
      pull (ρ (j y)) (average (ρ.comp (c y)) A) := by
  rw [pull_average,average]
  simp only [MonoidHom.comp_apply,hc.translate ha]

theorem CentralPair.trivial_center [Fintype Y] (hc : CentralPair i j c)
    {A : Sq d} (ha : Invariant (ρ.comp i) A)
    (ht : ∀ y, Invariant (ρ.comp (c y)) A) :
    Invariant ρ (average (ρ.comp j) A) := by
  refine invariant_generate hc.generate ?_ (average_invariant _ _)
  intro x
  rw [pull_average,average]
  simp only [MonoidHom.comp_apply,hc.translate ha]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have he : pull (ρ (c y x)) A = A := ht y x
  rw [he]

end BoundaryDomains.Forms
