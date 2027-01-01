import Theoretical.Objectives
import Theoretical.Counts
import Paper.PackingToRank

/-! The fifteen-axis construction, its numerical penalty, and the two specified finite graphs. -/

noncomputable section
namespace Fifteen

open PackingToRank

/-- Version of the compiler in which no assumption about a cost minimizer
appears in the statement. -/
theorem exact_profile {I X : Type} [Fintype I] [Fintype X] (P : I → Formula X) (b : ℕ)
    (hb : 15 * weights P * 114179 < b) (d : ℕ) :
    packingRank (graph P b) (15*d) + 15 * sInf (costs P d) = 15 * (Q P b * d) :=
  compile hb (minimum P d)

theorem constants : 93 + 15*93 = (1488 : ℕ) ∧ 93 + 44 + 93 + 4 + 1 = (235 : ℕ) ∧
    1488 + 3*235 = (2193 : ℕ) ∧ 235 + 2193 = (2428 : ℕ) ∧
    1488 + 2*235 + 2*2428 = (6814 : ℕ) ∧ 235 + 6814 = (7049 : ℕ) ∧
    1488 + 11*2428 = (28196 : ℕ) ∧ 15*93 + 12*7049 + 28196 = (114179 : ℕ) ∧
    15 * weights seven * 114179 = 25690275 ∧ B - 15 * weights seven * 114179 = 999974309725 := by
  rw [seven_weights]
  decide

theorem charge_G : 15 * weights seven * 114179 < B := by rw [seven_weights]; decide
theorem charge_C : 15 * weights twist * 114179 < B := by rw [twist_weights]; decide

theorem exact_G (d : ℕ) :
    packingRank G (15*d) + 15 * ⌈lambda * d⌉₊ = 15 * (Q seven B * d) :=
  compile charge_G (by rw [seven_equivalence]; exact seven_minimum d)

theorem exact_C {d : ℕ} (hd : 0 < d) :
    packingRank C (15*d) + 15 = 15 * (Q twist B * d) := by
  have hk : IsLeast (costs twist d) 1 := by rw [twist_equivalence]; exact twist_minimum hd
  exact compile charge_C hk

theorem bound_G (m : ℕ) : packingRank G m + ⌈lambda * m⌉₊ ≤ Q seven B * m := by
  have := packingRank_multiple G 15 m
  have := exact_G m
  omega

theorem bound_C {m : ℕ} (hm : 0 < m) : packingRank C m + 1 ≤ Q twist B * m := by
  have := packingRank_multiple C 15 m
  have := exact_C hm
  omega

/-- A uniform upper bound and a bounded unnormalized loss on the
multiples of fifteen identify the endpoint. -/
theorem endpoint {V : Type} [Fintype V] (H : SimpleGraph V) (a : ℝ)
    (hu : ∀ m : ℕ, 0 < m → (packingRank H m : ℝ) ≤ a*m)
    (hl : ∀ d : ℕ, 0 < d → 15*(a*d) ≤ packingRank H (15*d) + (15 : ℝ)) :
    packingNumber H = a := by
  apply le_antisymm (packingNumber_le fun m hm =>
    (div_le_iff₀ (by positivity)).mpr (hu m hm))
  by_contra! h
  have ha := sub_pos.mpr h
  obtain ⟨d,hd⟩ := exists_nat_gt (1 / (a - packingNumber H))
  have hd' : 0 < d := by
    exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 1 / (a - packingNumber H)) hd)
  rw [div_lt_iff₀ ha] at hd
  have hk := (div_le_iff₀ (by positivity)).mp
    (packingRatio_le H (show 0 < 15*d by positivity))
  push_cast at hk
  linarith [hl d hd']

theorem number_G : packingNumber G = (Q seven B : ℝ) - lambda := by
  apply endpoint
  · intro m _
    have h : (packingRank G m : ℝ) + ⌈lambda * m⌉₊ ≤ (Q seven B : ℝ)*m := by
      exact_mod_cast bound_G m
    linarith [Nat.le_ceil (lambda*m)]
  · intro d _
    have h : (packingRank G (15*d) : ℝ) + 15 * ⌈lambda*d⌉₊ = 15*((Q seven B : ℝ)*d) := by
      exact_mod_cast exact_G d
    linarith [Nat.ceil_lt_add_one (mul_nonneg (by linarith [lambda_interval.1] : 0 ≤ lambda)
      (Nat.cast_nonneg d))]

theorem number_C : packingNumber C = Q twist B := by
  apply endpoint
  · intro m hm
    have h : packingRank C m ≤ Q twist B * m := (Nat.le_succ _).trans (bound_C hm)
    exact_mod_cast h
  · intro d hd
    have h : (packingRank C (15*d) : ℝ) + 15 = 15*((Q twist B : ℝ)*d) := by
      exact_mod_cast exact_C hd
    exact h.ge

instance nonempty_G : Nonempty (Vertex seven B) := Fintype.card_pos_iff.mp (by rw [order_G]; decide)
instance nonempty_C : Nonempty (Vertex twist B) := Fintype.card_pos_iff.mp (by rw [order_C]; decide)

theorem strict_G {m : ℕ} (hm : 0 < m) :
    (packingRank G m : ℝ) / m < (Q seven B : ℝ) - lambda := by
  apply lt_of_le_of_ne ((packingRatio_le G hm).trans_eq number_G)
  intro h
  have hi := lambda_irrational.natCast_sub (Q seven B)
  rw [← h] at hi
  exact hi ⟨(packingRank G m : ℚ) / m,by simp⟩

theorem loss_G {d : ℕ} (hd : 0 < d) :
    packingNumber G - (packingRank G (15*d) : ℝ)/(↑(15*d : ℕ) : ℝ) =
      ((⌈lambda*d⌉₊ : ℝ) - lambda*d)/d ∧
    0 < ((⌈lambda*d⌉₊ : ℝ) - lambda*d)/d ∧
    ((⌈lambda*d⌉₊ : ℝ) - lambda*d)/d < 1/d := by
  have h : (packingRank G (15*d) : ℝ) + 15 * ⌈lambda*d⌉₊ = 15*((Q seven B : ℝ)*d) := by
    exact_mod_cast exact_G d
  have he : packingNumber G - (packingRank G (15*d) : ℝ)/(↑(15*d : ℕ) : ℝ) =
      ((⌈lambda*d⌉₊ : ℝ) - lambda*d)/d := by
    rw [number_G]
    push_cast
    field_simp
    linarith
  refine ⟨he,?_,?_⟩
  · rw [← he,number_G]
    exact sub_pos.mpr (strict_G (by positivity))
  · apply div_lt_div_of_pos_right _ (by positivity)
    linarith [Nat.ceil_lt_add_one (mul_nonneg (by linarith [lambda_interval.1] : 0 ≤ lambda)
      (Nat.cast_nonneg d))]

set_option synthInstance.maxSize 512 in
/-- The actual graph of the first list, including its transfer. -/
theorem specified_graph :
    Fintype.card (Label seven) = 38417 ∧ panels seven = 9267 ∧ Q seven B = 9267000000000015 ∧
    Fintype.card (Vertex seven B) = 139005000000000225 ∧
    Fintype.card (PackingToRank.Vertex (Vertex seven B)) = 278010000000000451 ∧
    (∀ d, packingRank G (15*d) + 15 * ⌈lambda * d⌉₊ = 15 * (Q seven B * d)) ∧
    (∀ m, packingRank G m + ⌈lambda * m⌉₊ ≤ Q seven B * m) ∧
    packingNumber G = Q seven B - lambda ∧
    xiF (transfer G) = 139005000000000225 + 1 / ((9267000000000015 : ℝ) - lambda) ∧
    Irrational (xiF (transfer G)) ∧ ¬ Attained (transfer G) := by
  have hi : Irrational (xiF (transfer G)) := by
    rw [irrational_transfer_iff,number_G]
    exact lambda_irrational.natCast_sub _
  refine ⟨raw_seven,seven_panels,seven_Q,order_G,?_,exact_G,bound_G,number_G,?_,hi,
    not_attained_of_irrational hi⟩
  · rw [transfer_card,order_G]
  · rw [xiF_transfer,order_G,number_G,seven_Q,one_div]
    norm_num

theorem specified_twist :
    panels twist = 8578 ∧ Q twist B = 8578000000000004 ∧
    Fintype.card (Vertex twist B) = 128670000000000060 ∧
    Fintype.card (PackingToRank.Vertex (Vertex twist B)) = 257340000000000121 ∧
    (∀ d, 0 < d → packingRank C (15*d) + 15 = 15 * (Q twist B * d)) ∧
    (∀ m, 0 < m → packingRank C m + 1 ≤ Q twist B * m) ∧
    packingNumber C = Q twist B ∧
    xiF (transfer C) = 128670000000000060 + 1 / (8578000000000004 : ℝ) ∧
    (∃ x : ℚ, xiF (transfer C) = x) ∧ ¬ Attained (transfer C) := by
  have hx : xiF (transfer C) = 128670000000000060 + 1 / (8578000000000004 : ℝ) := by
    rw [xiF_transfer,order_C,number_C,twist_Q,one_div]
    norm_num
  refine ⟨twist_panels,twist_Q,order_C,?_,fun _ hd => exact_C hd,fun _ hm => bound_C hm,
    number_C,hx,?_,?_⟩
  · rw [transfer_card,order_C]
  · exact ⟨128670000000000060 + 1 / (8578000000000004 : ℚ),by rw [hx]; norm_num⟩
  · rw [attained_transfer_iff]
    rintro ⟨m, hm, he⟩
    rw [number_C,div_eq_iff (by positivity)] at he
    have hh : packingRank C m = Q twist B * m := by exact_mod_cast he
    have := bound_C hm
    omega

end Fifteen
end
