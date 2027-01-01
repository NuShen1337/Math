import Theoretical.Packing

/-! # From projective packing to projective rank

On 24 December 2026 I answered both questions on page 28 of Mančinska and Roberson's Quantum
Homomorphisms. It took me only half an hour to solve a series of problems and extend the
results, so I was in no hurry to formalize the work at the time. It isn't cheap to formalize
the proofs and write a full paper. I learned of Ganz's preprint after finishing the Lean
proof. I used the formula at fixed rank to answer the further question he asked in Section 16.

The constructions below use Boundary Domains II. For the original graph
with fifteen axes, see Paper.SpecifiedGraphs and Paper.SpecifiedRates.
-/

noncomputable section
namespace PackingToRank

/-! ## Exact transfer at fixed rank, at the infimum and at attainment -/

section Transfer

variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D m r : ℕ}

/-- Feasibility at every prescribed pair of integer parameters. -/
theorem transfer_iff_packing :
    HasRepresentation (transfer G) (Fintype.card V * r + m) r ↔ r ≤ packingRank G m := by
  refine ⟨fun h => ?_, representation_of_packing⟩
  obtain ⟨k, he, hk⟩ := packing_of_representation h
  rwa [Nat.add_left_cancel he]

/-- In positive rank the residual dimension is necessarily positive. -/
theorem transfer_dimensions (hr : 0 < r) :
    HasRepresentation (transfer G) D r ↔
      ∃ m : ℕ, 0 < m ∧ D = Fintype.card V * r + m ∧ r ≤ packingRank G m := by
  constructor
  · intro h
    obtain ⟨m, he, hm⟩ := packing_of_representation h
    refine ⟨m, Nat.pos_of_ne_zero ?_, he, hm⟩
    rintro rfl
    rw [packingRank_zero] at hm
    exact hr.not_ge hm
  · rintro ⟨m, _, rfl, hm⟩
    exact representation_of_packing hm

theorem transfer_dim_lower (hr : 0 < r) (h : HasRepresentation (transfer G) D r) :
    Fintype.card V * r + 1 ≤ D := by
  obtain ⟨m, hm, rfl, _⟩ := (transfer_dimensions hr).mp h
  exact Nat.add_le_add_left hm _

/-- The least dimension at rank `r` is a fixed private cost plus the first
dimension in which the original packing has total rank at least `r`. -/
theorem rankDimension_transfer (G : SimpleGraph V) (hr : 0 < r) :
    rankDimension (transfer G) r = Fintype.card V * r + packingBudget G r := by
  refine le_antisymm (representation_of_packing (packingBudget_spec G hr).2).minimal ?_
  obtain ⟨m, hm, he, hu⟩ :=
    (transfer_dimensions hr).mp (rankDimension_spec (transfer G) r)
  rw [he]
  exact Nat.add_le_add_left
    (Nat.sInf_le (s := {k | 0 < k ∧ r ≤ packingRank G k}) ⟨hm, hu⟩) _

private theorem transfer_ratio (n m : ℕ) (hr : 0 < r) :
    ((n * r + m : ℕ) : ℝ) / r = n + ((r : ℝ) / m)⁻¹ := by
  rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ (by positivity), inv_div]

/-- The packing inequality gives a lower bound for every individual representation. -/
theorem transfer_ratio_lower (hr : 0 < r) (h : HasRepresentation (transfer G) D r) :
    Fintype.card V + (packingNumber G)⁻¹ ≤ (D : ℝ) / r := by
  obtain ⟨m, hm, rfl, hu⟩ := (transfer_dimensions hr).mp h
  rw [transfer_ratio _ _ hr]
  apply add_le_add_right
  exact (inv_le_inv₀ (packingNumber_pos G) (by positivity)).mpr
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)).trans
      (packingRatio_le G hm))

/-- Reciprocation exchanges the two endpoints. No maximizing order is assumed. -/
theorem xiF_transfer (G : SimpleGraph V) :
    xiF (transfer G) = Fintype.card V + (packingNumber G)⁻¹ := by
  refine le_antisymm ?_ (le_xiF fun _ _ hr h => transfer_ratio_lower hr h)
  rw [← sub_le_iff_le_add']
  let y := xiF (transfer G) - Fintype.card V
  have ha := packingNumber_pos G
  by_cases hy : 0 < y
  · apply (le_inv_comm₀ hy ha).mpr
    apply packingNumber_le
    intro m hm
    have ht := hm.trans_le (dim_le_packingRank G m)
    have h := (representation_of_packing (G := G) (m := m) (r := packingRank G m)
      le_rfl).rank_bound ht
    rw [transfer_ratio _ _ ht, ← sub_le_iff_le_add'] at h
    exact (le_inv_comm₀ (by positivity) hy).mpr h
  exact (le_of_not_gt hy).trans (inv_pos.mpr ha).le

/-- Attainment in one of the two finite-dimensional problems is equivalent
to attainment in the other. -/
theorem attained_transfer_iff (G : SimpleGraph V) :
    Attained (transfer G) ↔ PackingAttained G := by
  constructor
  · rintro ⟨D, r, hr, h, he⟩
    obtain ⟨m, hm, rfl, hu⟩ := (transfer_dimensions hr).mp h
    rw [transfer_ratio _ _ hr, xiF_transfer] at he
    have ha : (r : ℝ) / m = packingNumber G := inv_inj.mp (add_left_cancel he)
    refine ⟨m, hm, le_antisymm (packingRatio_le G hm) ?_⟩
    exact ha.ge.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _))
  · rintro ⟨m, hm, he⟩
    have hr := hm.trans_le (dim_le_packingRank G m)
    refine ⟨_, packingRank G m, hr, representation_of_packing (m := m) le_rfl, ?_⟩
    rw [transfer_ratio _ _ hr, he, xiF_transfer]

theorem irrational_transfer_iff (G : SimpleGraph V) :
    Irrational (xiF (transfer G)) ↔ Irrational (packingNumber G) := by
  rw [xiF_transfer]
  exact ⟨fun h => (Irrational.of_natCast_add _ h).of_inv,
    fun h => h.inv.natCast_add _⟩

end Transfer

/-! ## Exact integer optima and a single compiled graph -/

section Profile

open BoundaryDomains BoundaryDomains.Program

/-- Both inequalities for the seven-matrix minimum, in dimension d itself. -/
theorem seven_minimum (d : ℕ) : IsLeast (sevenCosts d) ⌈lambda * d⌉₊ := by
  constructor
  · obtain ⟨X,hX,he⟩ := quadratic_witness d
    rw [seven_charge hX] at he
    exact ⟨_, _, _, fun i => (hX (.inl i)).1, (hX (.inr false)).1, (hX (.inr true)).1, he⟩
  · rintro k ⟨U, V, W, hU, hV, hW, rfl⟩
    let X : Table SharedVar d := Sum.elim U (fun b => if b then W else V)
    have hX : Feasible .complex X := by
      rintro (i | b)
      · exact ⟨hU i, fun _ _ => trivial⟩
      · cases b
        · exact ⟨hV, fun _ _ => trivial⟩
        · exact ⟨hW, fun _ _ => trivial⟩
    have hl := quadratic_lower hX
    rw [seven_charge hX] at hl
    exact Nat.ceil_le.mpr hl

/-- Compile the seven-variable quadratic program once. The equation at
multiples of 11 uses ordinary natural addition, including at d = 0. -/
theorem quadratic_packing :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - lambda ∧
      (∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈lambda * d⌉₊ = 11 * (Q * d)) ∧
      ∀ m : ℕ, packingRank G m + ⌈lambda * m⌉₊ ≤ Q * m :=
  compile_ceiling (shared (quadraticTest 3)) (by linarith [lambda_interval.1] : 0 ≤ lambda)
    (fun d _ => quadratic_price d)

/-- G witnesses the whole packing profile. Its transfer witnesses the rank formula. -/
theorem irrational_profile :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - lambda ∧ 1 ≤ (Q : ℝ) - lambda ∧
      (∀ d : ℕ, packingRank G (11 * d) = 11 * (Q * d - ⌈lambda * d⌉₊)) ∧
      (∀ m : ℕ, packingRank G m + ⌈lambda * m⌉₊ ≤ Q * m) ∧
      Fintype.card (Vertex V) = 22 * Q + 1 ∧
      xiF (transfer G) = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - lambda) ∧
      Irrational (xiF (transfer G)) := by
  obtain ⟨V,f,e,G,Q,hn,hp,he,hm⟩ := quadratic_packing
  have hv : xiF (transfer G) = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - lambda) := by
    rw [xiF_transfer, hn, hp, one_div]
  refine ⟨V,f,e,G,Q,hn,hp,(one_le_packingNumber G).trans_eq hp,?_,hm,?_,hv,?_⟩
  · intro d
    rw [Nat.mul_sub, ← he d, Nat.add_sub_cancel]
  · rw [transfer_card, hn]
    omega
  · rw [hv, one_div]
    exact (lambda_irrational.natCast_sub Q).inv.natCast_add _

end Profile

/-!
## A finite graph with irrational projective rank

The same graph answers both questions in Section 7 of Mančinska and Roberson.
The graph comes from the complex compiler in Boundary Domains II.
-/

section Irrational

/-- Prescribe a nonnegative algebraic parameter. The integer offset and the
order of the graph come from the same compilation. -/
theorem algebraic_family {x : ℝ} (hx : 0 ≤ x) (ha : IsAlgebraic ℚ x) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 22 * Q + 1 ∧ 1 ≤ (Q : ℝ) - x ∧
      xiF H = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - x) := by
  obtain ⟨W, _, _, G, Q, hn, hp⟩ := algebraic_packing hx ha
  refine ⟨Vertex W, inferInstance, inferInstance, transfer G, Q, ?_, ?_, ?_⟩
  · rw [transfer_card, hn]
    omega
  · exact (one_le_packingNumber G).trans_eq hp
  · rw [xiF_transfer, hn, hp, one_div]

/-- Irrationality rules out equality for each individual finite ratio. -/
theorem strict_of_irrational {V : Type*} {G : SimpleGraph V} (hi : Irrational (xiF G))
    {D r : ℕ} (hr : 0 < r) (h : HasRepresentation G D r) :
    xiF G < (D : ℝ) / r := by
  refine (h.rank_bound hr).lt_of_ne ?_
  simpa only [Int.cast_natCast] using hi.ne_rational D r

theorem not_attained_of_irrational {V : Type*} {G : SimpleGraph V}
    (hi : Irrational (xiF G)) : ¬ Attained G := by
  rintro ⟨D, r, hr, h, he⟩
  exact (strict_of_irrational hi hr h).ne he.symm

/-- The short Boundary Domains argument with a square-root input.
Only the complex packing value is needed. We use the shared-cost theorem
and the complex compiler, without the hypotheses of the two-gap theorem. -/
theorem sqrt_two_example :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - Real.sqrt 2 ∧
      1 ≤ (Q : ℝ) - Real.sqrt 2 ∧
      xiF (transfer G) = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - Real.sqrt 2) ∧
      Irrational (xiF (transfer G)) ∧ ¬ Attained (transfer G) := by
  have ha : IsAlgebraic ℚ (Real.sqrt 2) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num)]
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  obtain ⟨V, f, e, G, Q, hn, hp⟩ := algebraic_packing (Real.sqrt_nonneg _) ha
  have hi : Irrational (xiF (transfer G)) := by
    rw [irrational_transfer_iff, hp]
    exact irrational_sqrt_two.natCast_sub Q
  refine ⟨V, f, e, G, Q, hn, hp, (one_le_packingNumber G).trans_eq hp, ?_, hi,
    not_attained_of_irrational hi⟩
  rw [xiF_transfer, hn, hp, one_div]

/-- Every positive error admits an actual finite representation. -/
theorem approximate {V : Type*} [Fintype V] (G : SimpleGraph V) {ε : ℝ} (hε : 0 < ε) :
    ∃ D r : ℕ, 0 < r ∧ HasRepresentation G D r ∧ (D : ℝ) / r < xiF G + ε := by
  obtain ⟨_, ⟨D, r, hr, h, rfl⟩, ht⟩ :=
    exists_lt_of_csInf_lt (ratios_nonempty G) (lt_add_of_pos_right (xiF G) hε)
  exact ⟨D, r, hr, h, ht⟩

/-- One graph, its cardinality, its exact endpoint and strict finite bounds. -/
theorem irrational_example :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 22 * Q + 1 ∧ 1 ≤ (Q : ℝ) - lambda ∧
      xiF H = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - lambda) ∧
      Irrational (xiF H) ∧ ¬ Attained H ∧
      ∀ D r : ℕ, 0 < r → HasRepresentation H D r → xiF H < (D : ℝ) / r := by
  obtain ⟨V, _, _, G, Q, _, _, hp, _, _, hn, hv, hi⟩ := irrational_profile
  exact ⟨Vertex V, inferInstance, inferInstance, transfer G, Q, hn, hp, hv, hi,
    not_attained_of_irrational hi,
    fun _ _ => strict_of_irrational hi⟩

/-- The two questions, with no compiler or packing API in the statement. -/
theorem counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      Irrational (xiF G) ∧ ¬ Attained G := by
  obtain ⟨V, f, e, H, _, _, _, _, hi, hn, _⟩ := irrational_example
  exact ⟨V, f, e, H, hi, hn⟩

theorem not_always_rational :
    ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      ∃ q : ℚ, xiF G = q) := by
  intro h
  obtain ⟨V, _, _, G, hi, _⟩ := counterexample
  obtain ⟨q, hq⟩ := h V G
  exact hi.ne_rat q hq

theorem not_always_attained :
    ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), Attained G) := by
  intro h
  obtain ⟨V, _, _, G, _, hn⟩ := counterexample
  exact hn (h V G)

end Irrational

/-! ## From lost packing rank to the first common rank and ambient dimension -/

section Budget

variable {V : Type*} {G : SimpleGraph V} {D r m : ℕ} {ε : ℝ}

theorem rankBudget_le (hr : 0 < r) (h : HasRepresentation G D r)
    (he : (D : ℝ) / r ≤ xiF G + ε) : rankBudget G ε ≤ r :=
  Nat.sInf_le (s := {s : ℕ | 0 < s ∧ (rankDimension G s : ℝ) / s ≤ xiF G + ε})
    ⟨hr, (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.minimal) (Nat.cast_nonneg _)).trans he⟩

theorem dimBudget_le (hr : 0 < r) (h : HasRepresentation G D r)
    (he : (D : ℝ) / r ≤ xiF G + ε) : dimBudget G ε ≤ D :=
  Nat.sInf_le (s := {d : ℕ | ∃ s : ℕ, 0 < s ∧ HasRepresentation G d s ∧
    (d : ℝ) / s ≤ xiF G + ε}) ⟨r,hr,h,he⟩

variable [Fintype V]

theorem rankBudget_spec (G : SimpleGraph V) (hε : 0 < ε) :
    0 < rankBudget G ε ∧
      (rankDimension G (rankBudget G ε) : ℝ) / rankBudget G ε ≤ xiF G + ε := by
  obtain ⟨D,r,hr,h,he⟩ := approximate G hε
  exact Nat.sInf_mem (s := {s : ℕ | 0 < s ∧ (rankDimension G s : ℝ) / s ≤ xiF G + ε})
    ⟨r,hr,(div_le_div_of_nonneg_right (Nat.cast_le.mpr h.minimal) (Nat.cast_nonneg _)).trans he.le⟩

theorem dimBudget_spec (G : SimpleGraph V) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ HasRepresentation G (dimBudget G ε) r ∧
      (dimBudget G ε : ℝ) / r ≤ xiF G + ε := by
  obtain ⟨D,r,hr,h,he⟩ := approximate G hε
  exact Nat.sInf_mem (s := {d : ℕ | ∃ s : ℕ, 0 < s ∧ HasRepresentation G d s ∧
    (d : ℝ) / s ≤ xiF G + ε}) ⟨D,r,hr,h,he.le⟩

variable [Nonempty V]

theorem rankBudget_le_dimBudget (G : SimpleGraph V) (hε : 0 < ε) :
    rankBudget G ε ≤ dimBudget G ε := by
  obtain ⟨r,hr,h,he⟩ := dimBudget_spec G hε
  exact (rankBudget_le hr h he).trans h.rank_le

/-- Exact identity before bounding either of the two error terms. -/
theorem transfer_gap (G : SimpleGraph V) (m : ℕ) (hr : 0 < r) :
    (((Fintype.card V * r + m : ℕ) : ℝ) / r - xiF (transfer G)) * (packingNumber G * r) =
      packingNumber G * m - r := by
  have hp := packingNumber_pos G
  rw [xiF_transfer]
  push_cast
  field_simp
  ring

theorem transfer_error_iff (G : SimpleGraph V) (m : ℕ) (hr : 0 < r) :
    ((Fintype.card V * r + m : ℕ) : ℝ) / r ≤ xiF (transfer G) + ε ↔
      packingNumber G * m - r ≤ ε * (packingNumber G * r) := by
  have hp := packingNumber_pos G
  rw [← sub_le_iff_le_add', ← mul_le_mul_iff_left₀ (by positivity : 0 < packingNumber G * r),
    transfer_gap G m hr]

/-- Any admissible ratio within one of the infimum has at most 2r extra dimensions. -/
theorem transfer_residual_le (G : SimpleGraph V) (m : ℕ) (hr : 0 < r) (h₁ : ε ≤ 1)
    (he : ((Fintype.card V * r + m : ℕ) : ℝ) / r ≤ xiF (transfer G) + ε) :
    m ≤ 2*r := by
  have hi : (packingNumber G)⁻¹ ≤ 1 :=
    (inv_le_one₀ (packingNumber_pos G)).mpr (one_le_packingNumber G)
  rw [xiF_transfer, div_le_iff₀ (by positivity)] at he
  push_cast at he
  have h : (m : ℝ) ≤ 2 * r := by
    linarith [mul_le_mul_of_nonneg_right (add_le_add hi h₁) (Nat.cast_nonneg (α := ℝ) r)]
  exact_mod_cast h

/-- Evaluate the arithmetic constraints at the least admissible common rank. -/
theorem rankBudget_residual (G : SimpleGraph V) (hε : 0 < ε) (h₁ : ε ≤ 1) :
    let r := rankBudget (transfer G) ε
    ∃ m : ℕ, 0 < m ∧ r ≤ packingRank G m ∧ m ≤ 2*r ∧
      packingNumber G * m - r ≤ ε * (packingNumber G * r) := by
  intro r
  obtain ⟨hr,he⟩ := rankBudget_spec (transfer G) hε
  obtain ⟨m,hm,hd,hu⟩ := (transfer_dimensions hr).mp (rankDimension_spec (transfer G) _)
  rw [hd] at he
  exact ⟨m,hm,hu,transfer_residual_le G m hr h₁ he,(transfer_error_iff G m hr).mp he⟩

/-- One packing with loss at most ε m supplies a small ambient dimension. -/
theorem dimBudget_of_loss (G : SimpleGraph V) (hε : 0 < ε) (hm : 0 < m)
    (hl : packingNumber G * m - packingRank G m ≤ ε * m) :
    dimBudget (transfer G) ε ≤ (Fintype.card V ^ 2 + 1) * m := by
  have hu := dim_le_packingRank G m
  have hr := hm.trans_le hu
  have h : (m : ℝ) ≤ packingNumber G * packingRank G m :=
    (Nat.cast_le.mpr hu).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_packingNumber G))
  have he := (transfer_error_iff G m hr).mpr (hl.trans (mul_le_mul_of_nonneg_left h hε.le))
  refine (dimBudget_le hr (representation_of_packing (G := G) (m := m) le_rfl) he).trans ?_
  rw [add_mul, one_mul, sq, mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (packingRank_le G m)) _

end Budget

/-! ## Two quantitative bounds in terms of the unnormalized packing loss -/

section Scales

variable {V : Type*} [Fintype V] [Nonempty V]

private theorem window {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ 1 ≤ t * N ∧ t * N ≤ 2 := by
  have hl := Nat.le_ceil (1/t)
  have hv := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1/t)
  refine ⟨⌈1/t⌉₊, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ ht).mp hl
  · have h := mul_lt_mul_of_pos_left hv ht
    rw [mul_add, mul_one, mul_one_div_cancel ht.ne'] at h
    linarith

private theorem scale_of_loss (G : SimpleGraph V) (s : ℝ → ℝ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hs : ∀ ε, 0 < ε → 0 < s ε)
    (lower : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ m r : ℕ, 0 < m → r ≤ packingRank G m →
      m ≤ 2*r → packingNumber G * m - r ≤ ε * (packingNumber G * r) → c ≤ s ε * r)
    (upper : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ m : ℕ, 0 < m ∧
      packingNumber G * m - packingRank G m ≤ ε * m ∧ s ε * m ≤ C) :
    BudgetBounds (transfer G) s c (↑(Fintype.card V ^ 2 + 1 : ℕ) * C) := by
  let K := Fintype.card V ^ 2 + 1
  have hk : 0 < K := Nat.succ_pos _
  refine ⟨hc,by positivity,fun ε hε h₁ => ?_⟩
  obtain ⟨m,hm,hr,hu,he⟩ := rankBudget_residual G hε h₁
  refine ⟨lower ε hε h₁ m _ hm hr hu he,rankBudget_le_dimBudget _ hε,?_⟩
  obtain ⟨k,hk',hl,ht⟩ := upper ε hε h₁
  have hd : (dimBudget (transfer G) ε : ℝ) ≤ (K : ℝ) * k := by
    exact_mod_cast dimBudget_of_loss G hε hk' hl
  refine (mul_le_mul_of_nonneg_left hd (hs ε hε).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

/-- The loss estimates work at any fixed positive stride. -/
theorem reciprocal_scale_at (G : SimpleGraph V) (w : ℕ) (hw : 0 < w)
    (hl : ∀ m : ℕ, 0 < m → 1 ≤ packingNumber G * m - packingRank G m)
    (hu : ∀ d : ℕ, 0 < d → packingNumber G * (↑(w*d : ℕ) : ℝ) - packingRank G (w*d) ≤ 2*w) :
    BudgetBounds (transfer G) id (packingNumber G)⁻¹ (↑(Fintype.card V ^ 2 + 1 : ℕ) * (4*w)) := by
  have hp := packingNumber_pos G
  apply scale_of_loss G id (inv_pos.mpr hp) (by positivity : (0 : ℝ) < 4*w) (fun _ => id)
  · intro ε _ _ m r hm hr _ he
    change (packingNumber G)⁻¹ ≤ ε * r
    rw [← one_div, div_le_iff₀ hp]
    linarith [hl m hm, Nat.cast_le (α := ℝ) |>.mpr hr]
  · intro ε hε h₁
    obtain ⟨N,hN,ha,hb⟩ := window hε h₁
    have hmul := Nat.cast_nonneg (α := ℝ) w
    refine ⟨w*(2*N),by positivity,(hu _ (by positivity : 0 < 2*N)).trans ?_,?_⟩
    · push_cast
      linarith only [mul_le_mul_of_nonneg_left ha hmul]
    · simp only [id_eq]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hb hmul]

/-- Rank loss bounded below by one at every positive order and bounded
above by 22 at multiples of 11 gives reciprocal first budgets. -/
theorem reciprocal_scale (G : SimpleGraph V)
    (hl : ∀ m : ℕ, 0 < m → 1 ≤ packingNumber G * m - packingRank G m)
    (hu : ∀ d : ℕ, 0 < d → packingNumber G * (↑(11*d : ℕ) : ℝ) - packingRank G (11*d) ≤ 22) :
    BudgetBounds (transfer G) id (packingNumber G)⁻¹ (↑(Fintype.card V ^ 2 + 1 : ℕ) * 44) := by
  have h := reciprocal_scale_at G 11 (by decide) hl (by
    simpa only [Nat.cast_ofNat,show (2:ℝ)*11 = 22 by norm_num] using hu)
  simpa only [Nat.cast_ofNat,show (4:ℝ)*11 = 44 by norm_num] using h

/-- The Pell-window estimate at arbitrary stride. -/
theorem quadratic_scale_at (G : SimpleGraph V) (w : ℕ) (hw : 0 < w) (Q : ℕ) (hp : packingNumber G = Q - lambda)
    (he : ∀ d : ℕ, packingRank G (w * d) + w * ⌈lambda * d⌉₊ = w * (Q * d)) :
    BudgetBounds (transfer G) Real.sqrt (Real.sqrt (1 / (32 * packingNumber G)))
      (↑(Fintype.card V ^ 2 + 1 : ℕ) * (56*w)) := by
  have ha := packingNumber_pos G
  apply scale_of_loss G Real.sqrt
    (Real.sqrt_pos.mpr (by positivity : 0 < 1/(32*packingNumber G)))
    (by positivity : (0 : ℝ) < 56*w) (fun _ => Real.sqrt_pos.mpr)
  · intro ε hε _ m r hm hr hm' hl
    have hr' : (r : ℝ) ≤ (Q - lambda) * m := by
      rw [← hp]
      exact (Nat.cast_le.mpr hr).trans ((div_le_iff₀ (by positivity)).mp (packingRatio_le G hm))
    have hsep := quadratic_separation hm hr'
    rw [← hp] at hsep
    have hm'' : (m : ℝ) ≤ 2*r := by exact_mod_cast hm'
    have hb := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 16 * m)
    have hc := mul_le_mul_of_nonneg_right hm''
      (by positivity : (0 : ℝ) ≤ 16 * (ε * (packingNumber G * r)))
    have h : 1 / (32 * packingNumber G) ≤ ε * r^2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hsep, hb, hc]
    simpa only [Real.sqrt_mul hε.le, Real.sqrt_sq (Nat.cast_nonneg r)]
      using Real.sqrt_le_sqrt h
  · intro ε hε h₁
    have hs := Real.sqrt_pos.mpr hε
    have hs' : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt h₁
    obtain ⟨N,hN,hN₁,hN₂⟩ := window hs hs'
    obtain ⟨_,q,_,hq,hq',_,hb⟩ := ceiling_window N hN
    have hq₀ := hN.trans_le hq
    have hq₁ := hN₁.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) hs.le)
    have hq₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hq') hs.le
    have hsq := one_le_pow₀ hq₁ (n := 2)
    rw [mul_pow, Real.sq_sqrt hε.le] at hsq
    let d := 4*q
    have hd : 0 < d := by unfold d; positivity
    have hcost : (packingRank G (w*d) : ℝ) + w * ⌈lambda * d⌉₊ = w * ((Q : ℝ) * d) := by
      exact_mod_cast he d
    have hmul := Nat.cast_nonneg (α := ℝ) w
    refine ⟨w*d, by positivity, ?_, ?_⟩
    · rw [hp, show (packingRank G (w*d) : ℝ) = _ from eq_sub_of_add_eq hcost]
      apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < q)
      unfold d
      push_cast at hb ⊢
      linarith only [mul_le_mul_of_nonneg_left hsq hmul, mul_le_mul_of_nonneg_left hb hmul]
    · unfold d
      push_cast at hq₂ ⊢
      linarith only [mul_le_mul_of_nonneg_left hq₂ hmul, mul_le_mul_of_nonneg_left hN₂ hmul]

/-- The one-sided quadratic separation and the Pell windows give
inverse-square-root first budgets. -/
theorem quadratic_scale (G : SimpleGraph V) (Q : ℕ) (hp : packingNumber G = Q - lambda)
    (he : ∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈lambda * d⌉₊ = 11 * (Q * d)) :
    BudgetBounds (transfer G) Real.sqrt (Real.sqrt (1 / (32 * packingNumber G)))
      (↑(Fintype.card V ^ 2 + 1 : ℕ) * 616) := by
  simpa only [Nat.cast_ofNat,show (56:ℝ)*11 = 616 by norm_num] using
    quadratic_scale_at G 11 (by decide) Q hp he

end Scales

/-! ## A rational endpoint missed at every positive order -/

section Rational

/-- A deficit of exactly eleven at multiples of eleven and at least one
in every positive dimension. -/
theorem rational_packing :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (C : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber C = Q ∧
      (∀ d : ℕ, 0 < d → packingRank C (11 * d) + 11 = 11 * (Q * d)) ∧
      ∀ m : ℕ, 0 < m → packingRank C m + 1 ≤ Q * m := by
  obtain ⟨V,f,e,C,Q,hn,hp,he,hu⟩ := compile_numerator twistProgram (fun _ => 1) twist_best
    fun d hd => by rw [twist_price hd, Nat.cast_one]
  rw [sub_zero] at hp
  exact ⟨V,f,e,C,Q,hn,hp,fun d hd => by simpa only [mul_one] using he d hd,hu⟩

/-- The same nonattainment phenomenon persists when the endpoint is rational. -/
theorem rational_unattained :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V) (Q : ℕ),
      0 < Q ∧ Fintype.card V = 22 * Q + 1 ∧
      xiF H = (↑(11 * Q : ℕ) : ℝ) + 1 / (Q : ℝ) ∧
      (∃ q : ℚ, xiF H = q) ∧ ¬ Attained H ∧ BudgetScale H id := by
  obtain ⟨V,_,_,C,Q,hn,hp,hc,hu⟩ := rational_packing
  have hv : xiF (transfer C) = (↑(11 * Q : ℕ) : ℝ) + 1 / (Q : ℝ) := by
    rw [xiF_transfer, hn, hp, one_div]
  refine ⟨Vertex V,inferInstance,inferInstance,transfer C,Q,?_,?_,hv,?_,?_,?_⟩
  · have hpos := (packingNumber_pos C).trans_eq hp
    exact_mod_cast hpos
  · rw [transfer_card, hn]
    omega
  · exact ⟨(↑(11 * Q : ℕ) : ℚ) + 1 / Q, by push_cast at hv ⊢; exact hv⟩
  · rw [attained_transfer_iff]
    rintro ⟨m, hm, he⟩
    rw [hp, div_eq_iff (by positivity)] at he
    have h : packingRank C m = Q * m := by exact_mod_cast he
    have := hu m hm
    omega
  · refine ⟨_, _, reciprocal_scale C ?_ ?_⟩
    · intro m hm
      rw [hp, le_sub_iff_add_le']
      exact_mod_cast hu m hm
    · intro d hd
      have h : (packingRank C (11*d) : ℝ) + 11 = 11 * ((Q : ℝ)*d) := by
        exact_mod_cast hc d hd
      rw [hp]
      push_cast
      linarith

end Rational

/-! ## Equal orders and equal irrational endpoints with different first budgets -/

section Rates

/-- The very graph supplied by the quadratic construction has
inverse-square-root first budgets. -/
theorem quadratic_budgets :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - lambda ∧
      (∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈lambda * d⌉₊ = 11 * (Q * d)) ∧
      Irrational (xiF (transfer G)) ∧ ¬ Attained (transfer G) ∧
      BudgetScale (transfer G) Real.sqrt := by
  obtain ⟨V,f,e,G,Q,hn,hp,he,_⟩ := quadratic_packing
  have hi : Irrational (xiF (transfer G)) :=
    (irrational_transfer_iff G).mpr (hp.symm ▸ lambda_irrational.natCast_sub Q)
  exact ⟨V,f,e,G,Q,hn,hp,he,hi,not_attained_of_irrational hi,_,_,quadratic_scale G Q hp he⟩

/-- Add either disjoint cliques or the twist graph before transferring.
Both have the same number of vertices and the same packing number. -/
theorem two_speeds :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : Nonempty V) (_ : Nonempty W)
      (H : SimpleGraph V) (K : SimpleGraph W),
      Fintype.card V = Fintype.card W ∧ xiF H = xiF K ∧ Irrational (xiF H) ∧
      BudgetScale H Real.sqrt ∧ BudgetScale K id := by
  obtain ⟨V,_,_,G,Q,_,hp,he,_⟩ := quadratic_packing
  obtain ⟨W,_,_,C,R,hw,hc,hce,hcu⟩ := rational_packing
  obtain ⟨U,_,B,hu,hb,hbe⟩ := clique_padding R
  have hn : Fintype.card (V ⊕ U) = Fintype.card (V ⊕ W) := by
    rw [Fintype.card_sum, Fintype.card_sum, hu, hw]
  have ha : packingNumber (G ⊕g B) = (↑(Q + R : ℕ) : ℝ) - lambda := by
    rw [packingNumber_union, hp, hb, Nat.cast_add]
    ring
  have hfast (d : ℕ) : packingRank (G ⊕g B) (11*d) + 11 * ⌈lambda * d⌉₊ =
      11 * ((Q + R) * d) := by
    rw [packingRank_union, hbe, add_right_comm, he]
    ring
  refine ⟨Vertex (V ⊕ U),Vertex (V ⊕ W),inferInstance,inferInstance,inferInstance,inferInstance,
    transfer (G ⊕g B),transfer (G ⊕g C),?_,?_,?_,⟨_,_,quadratic_scale _ _ ha hfast⟩,?_⟩
  · rw [transfer_card, transfer_card, hn]
  · rw [xiF_transfer, xiF_transfer, hn, packingNumber_union, packingNumber_union, hb, hc]
  · rw [irrational_transfer_iff, ha]
    exact lambda_irrational.natCast_sub _
  · refine ⟨_, _, reciprocal_scale (G ⊕g C) ?_ ?_⟩
    · intro m hm
      have h₁ := (div_le_iff₀ (by positivity)).mp (packingRatio_le G hm)
      have h₂ : (packingRank C m : ℝ) + 1 ≤ (R : ℝ) * m := by exact_mod_cast hcu m hm
      rw [packingNumber_union, packingRank_union, hc, Nat.cast_add]
      linarith
    · intro d hd
      have h₁ : (packingRank G (11*d) : ℝ) + 11 * ⌈lambda*d⌉₊ = 11 * ((Q : ℝ)*d) := by
        exact_mod_cast he d
      have h₂ : (packingRank C (11*d) : ℝ) + 11 = 11 * ((R : ℝ)*d) := by
        exact_mod_cast hce d hd
      have h₃ := Nat.ceil_lt_add_one (mul_nonneg (by linarith [lambda_interval.1] : 0 ≤ lambda)
        (Nat.cast_nonneg d))
      rw [packingNumber_union, packingRank_union, hp, hc]
      push_cast
      linarith

end Rates

/-! ## Algebraic projective ranks of prescribed degree -/

section Degree

open IntermediateField

/-- Each nonnegative real algebraic input and the corresponding endpoint
generate the same subfield of ℝ over ℚ. -/
theorem algebraic_field {x : ℝ} (hx : 0 ≤ x) (ha : IsAlgebraic ℚ x) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      IsAlgebraic ℚ (xiF H) ∧ ℚ⟮xiF H⟯ = ℚ⟮x⟯ ∧
      (minpoly ℚ (xiF H)).natDegree = (minpoly ℚ x).natDegree := by
  obtain ⟨V,f,e,H,Q,_,_,hv⟩ := algebraic_family hx ha
  rw [one_div] at hv
  have hb : IsAlgebraic ℚ (xiF H) := by
    rw [hv]
    exact (isAlgebraic_natCast _).add ((isAlgebraic_natCast Q).sub ha).inv
  have he : ℚ⟮xiF H⟯ = ℚ⟮x⟯ := by rw [hv, endpoint_field]
  exact ⟨V,f,e,H,hb,he,degree_of_field_eq hb ha he⟩

/-- All positive algebraic degrees occur. -/
theorem every_degree {k : ℕ} (hk : 0 < k) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      IsAlgebraic ℚ (xiF H) ∧ (minpoly ℚ (xiF H)).natDegree = k := by
  obtain ⟨ha,hd⟩ := radical_degree hk
  obtain ⟨V,f,e,H,hb,_,he⟩ := algebraic_field (Real.rpow_nonneg (by norm_num) _) ha
  exact ⟨V,f,e,H,hb,he.trans hd⟩

/-- Each degree above one gives a further negative instance of both questions. -/
theorem prescribed_degree {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      IsAlgebraic ℚ (xiF H) ∧ (minpoly ℚ (xiF H)).natDegree = k ∧
      Irrational (xiF H) ∧ ¬ Attained H := by
  obtain ⟨V,f,e,H,ha,hd⟩ := every_degree (by omega : 0 < k)
  have hi := irrational_of_degree ha (by omega)
  exact ⟨V,f,e,H,ha,hd,hi,not_attained_of_irrational hi⟩

end Degree

end PackingToRank
