import Theoretical.Foundations.GroupTables.GeneratorRepair

/-! # Rank distance on the unit group and the translation average -/

noncomputable section
namespace BoundaryDomains.LocalRepair

open RankCost Matrix Finset

variable {d : ℕ} {G : Type*} [Group G]

theorem gap_comm (u v : (Sq d)ˣ) : gap u v = gap v u := by
  unfold gap
  rw [← neg_sub,RankCost.neg]

theorem gap_triangle (u v w : (Sq d)ˣ) : gap u w ≤ gap u v + gap v w :=
  RankCost.triangle _ _ _

theorem gap_left (u v w : (Sq d)ˣ) : gap (u*v) (u*w) = gap v w := by
  unfold gap
  rw [Units.val_mul,Units.val_mul,← mul_sub]
  exact rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp u.isUnit)

theorem gap_right (u v w : (Sq d)ˣ) : gap (u*w) (v*w) = gap u v := by
  unfold gap
  rw [Units.val_mul,Units.val_mul,← sub_mul]
  exact rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp w.isUnit)

theorem gap_inv (u v : (Sq d)ˣ) : gap u⁻¹ v⁻¹ = gap u v := by
  rw [← gap_left u,← gap_right _ _ v,mul_assoc u v⁻¹ v]
  simp [gap_comm v u]

theorem gap_product (u v w t : (Sq d)ˣ) : gap (u*v) (w*t) ≤ gap u w + gap v t := by
  have h := gap_triangle (u*v) (w*v) (w*t)
  rwa [gap_right,gap_left] at h

theorem shift_one (T : G → (Sq d)ˣ) (h : G) : shift T 1 h = 1 := by
  simp [shift]

theorem shift_comp (T : G → (Sq d)ˣ) (g h t : G) :
    shift T g (h*t) * shift T h t = shift T (g*h) t := by
  simp [shift,mul_assoc]

theorem shift_error (T : G → (Sq d)ˣ) (g h : G) : gap (shift T g h) (T g) = charge T g h := by
  rw [gap_comm,← gap_right _ _ (T h)]
  simp [shift,charge]

theorem shift_gap (T : G → (Sq d)ˣ) (g h t : G) :
    gap (shift T g h) (shift T g (h*t)) ≤ charge T (g*h) t + charge T h t := by
  have he : shift T g h = T (g*h)*T t*(T h*T t)⁻¹ := by simp [shift,mul_assoc]
  rw [he]
  refine (gap_product _ _ _ _).trans ?_
  rw [gap_inv]
  unfold charge
  rw [mul_assoc]

variable [Fintype G]

theorem sum_left (g : G) (f : G → ℕ) : ∑ h, f (g*h) = ∑ h, f h :=
  Equiv.sum_comp (Equiv.mulLeft g) f

theorem shift_sum (T : G → (Sq d)ˣ) (g : G) :
    ∑ h, ∑ u, gap (shift T g h) (shift T g u) ≤ 2*mass T := by
  calc
    _ = ∑ h, ∑ t, gap (shift T g h) (shift T g (h*t)) := by
      exact sum_congr rfl (fun h _ => (sum_left h (fun u => gap (shift T g h) (shift T g u))).symm)
    _ ≤ ∑ h, ∑ t, (charge T (g*h) t + charge T h t) :=
      sum_le_sum (fun h _ => sum_le_sum (fun t _ => shift_gap T g h t))
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_left g (fun a => ∑ b, charge T a b),two_mul]
      rfl

theorem select_translates (T : G → (Sq d)ˣ) :
    ∃ ψ : G → (Sq d)ˣ, ψ 1 = 1 ∧ ∀ g,
      Fintype.card G * ∑ t, gap (ψ g) (shift T g t) ≤ 2*mass T := by
  let f (g h : G) := ∑ t, gap (shift T g h) (shift T g t)
  have hs (g : G) : ∃ h, ∀ t, f g h ≤ f g t := by
    obtain ⟨h,_,hh⟩ := exists_min_image univ (f g) univ_nonempty
    exact ⟨h,fun t => hh t (mem_univ _)⟩
  choose a ha using hs
  refine ⟨fun g => shift T g (a g),shift_one T _,fun g => ?_⟩
  have ht : ∑ _t : G, f g (a g) ≤ ∑ t, f g t :=
    sum_le_sum (fun t _ => ha g t)
  rw [sum_const,card_univ,smul_eq_mul] at ht
  exact ht.trans (shift_sum T g)

end BoundaryDomains.LocalRepair
