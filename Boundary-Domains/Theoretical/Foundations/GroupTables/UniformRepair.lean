import Theoretical.Foundations.GroupTables.Translation

/-! # A uniform correction in the original dimension -/

noncomputable section
namespace BoundaryDomains.LocalRepair

open RankCost Matrix Finset

variable {d : ℕ} {G : Type*} [Group G] [Fintype G] {T ψ : G → (Sq d)ˣ}

theorem translated_distance (hn : 2 ≤ Fintype.card G)
    (hp : ∀ g, Fintype.card G * ∑ t, gap (ψ g) (shift T g t) ≤ 2*mass T) (g : G) :
    Fintype.card G * gap (ψ g) (T g) ≤ 2*mass T := by
  have h : ∑ _t : G, gap (ψ g) (T g) ≤
      ∑ t, (gap (ψ g) (shift T g t) + gap (shift T g t) (T g)) :=
    sum_le_sum (fun t _ => gap_triangle _ _ _)
  simp_rw [shift_error] at h
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib] at h
  have hh : ∑ t, charge T g t ≤ mass T :=
    single_le_sum (f := fun a => ∑ b, charge T a b) (fun _ _ => Nat.zero_le _) (mem_univ g)
  have h1 : ∑ t, gap (ψ g) (shift T g t) ≤ mass T :=
    Nat.le_of_mul_le_mul_left ((hp g).trans (Nat.mul_le_mul_right _ hn)) Fintype.card_pos
  omega

theorem translated_defect
    (hp : ∀ g, Fintype.card G * ∑ t, gap (ψ g) (shift T g t) ≤ 2*mass T) (g h : G) :
    Fintype.card G * (Fintype.card G * charge ψ g h) ≤ 6*mass T := by
  have ht (t : G) : charge ψ g h ≤ gap (ψ g) (shift T g (h*t)) +
      gap (ψ h) (shift T h t) + gap (ψ (g*h)) (shift T (g*h) t) := by
    refine (gap_triangle _ (shift T g (h*t) * shift T h t) _).trans ?_
    refine Nat.add_le_add (gap_product _ _ _ _) ?_
    rw [shift_comp,gap_comm]
  have hh := sum_le_sum (s := univ) (fun t _ => ht t)
  simp_rw [sum_add_distrib] at hh
  rw [sum_const,card_univ,smul_eq_mul,sum_left h
    (fun t => gap (ψ g) (shift T g t))] at hh
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [mul_add,mul_add]
  have h1 := hp g
  have h2 := hp h
  have h3 := hp (g*h)
  omega

variable {S : Type*} [Fintype S]

theorem generator_price (s : S → G)
    (hp : ∀ g, Fintype.card G * ∑ t, gap (ψ g) (shift T g t) ≤ 2*mass T) :
    Fintype.card G * (∑ i, ∑ b, charge ψ (s i) b) ≤ 6*Fintype.card S*mass T := by
  have he (i : S) : Fintype.card G * (∑ b, charge ψ (s i) b) ≤ 6*mass T := by
    have hh := sum_le_sum (s := univ) (fun b _ => translated_defect hp (s i) b)
    rw [← mul_sum,← mul_sum,sum_const,card_univ,smul_eq_mul] at hh
    exact Nat.le_of_mul_le_mul_left hh Fintype.card_pos
  have h := sum_le_sum (s := univ) (fun i _ => he i)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at h
  refine h.trans_eq ?_
  ring

theorem uniform_matrix (s : S → G) (hs : Generates s) (hn : 2 ≤ Fintype.card G)
    (T : G → (Sq d)ˣ) :
    ∃ ρ : G →* Sq d, ∀ g,
      Fintype.card G * (ρ g - (T g : Sq d)).rank ≤ (6*Fintype.card S + 2)*mass T := by
  obtain ⟨ψ,h1,hp⟩ := select_translates T
  obtain ⟨ρ,hρ⟩ := generator_matrix s hs (fun g => (ψ g : Sq d)) (by rw [h1,Units.val_one])
  refine ⟨ρ,fun g => ?_⟩
  have he : (ρ g - (ψ g : Sq d)).rank ≤ ∑ i, ∑ b, charge ψ (s i) b := hρ g
  refine (Nat.mul_le_mul_left _ (RankCost.triangle _ (ψ g : Sq d) _)).trans ?_
  rw [mul_add,add_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ he).trans (generator_price s hp))
    (translated_distance hn hp g)

theorem repair_242 (s : S → G) (hs : Generates s) (hc : Fintype.card S ≤ 40)
    (hn : 2 ≤ Fintype.card G) (T : G → (Sq d)ˣ) :
    ∃ ρ : G →* Sq d, ∀ g, (ρ g - (T g : Sq d)).rank ≤ 242*mass T / Fintype.card G := by
  obtain ⟨ρ,hρ⟩ := uniform_matrix s hs hn T
  refine ⟨ρ,fun g => (Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_⟩
  rw [mul_comm]
  exact (hρ g).trans (Nat.mul_le_mul_right _ (by omega))

end BoundaryDomains.LocalRepair
