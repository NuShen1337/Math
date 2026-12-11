import Theoretical.Encryption.InnerMatrixScheme

/-! Exact combinatorial uniformity of the concrete fixed-weight unranking algorithm. -/
namespace NuSeal.ModuloSampler
open scoped BigOperators
open InnerMatrixScheme FiniteRealLaw

/-- The finite space of binary vectors of exactly the requested weight. -/
abbrev FixedWeight (m h : Nat) := {x : Fin m → Bool // weight x = h}

/-- Executable lexicographic rank, using the same zero-before-one order as `unrank`. -/
def rank : (m : Nat) → Nat → (Fin m → Bool) → Nat
  | 0, _, _ => 0
  | m + 1, h, x =>
    if x 0 then m.choose h + rank m (h - 1) (fun i => x i.succ)
    else rank m h (fun i => x i.succ)

theorem weight_succ {m : Nat} (x : Fin (m + 1) → Bool) :
    weight x = (if x 0 then 1 else 0) + weight (fun i : Fin m => x i.succ) := by
  simp only [InnerMatrixScheme.weight, Fin.sum_univ_succ]

theorem weight_le {m : Nat} (x : Fin m → Bool) : weight x ≤ m := by
  calc
    weight x ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum (fun i _ => by split <;> omega)
    _ = m := by simp

theorem choose_split {m h : Nat} (hh : h ≠ 0) :
    (m + 1).choose h = m.choose (h - 1) + m.choose h := by
  have he : h - 1 + 1 = h := by omega
  conv_lhs => rw [← he, Nat.choose_succ_succ]
  simp only [Nat.succ_eq_add_one, he]

/-- The recursive rank always falls within the binomially sized rank interval. -/
theorem rank_lt {m h : Nat} (x : Fin m → Bool) (hx : weight x = h) :
    rank m h x < m.choose h := by
  induction m generalizing h with
  | zero =>
    have he : h = 0 := by simpa [InnerMatrixScheme.weight] using hx.symm
    rw [he]
    simp [rank]
  | succ m ih =>
    have hw := weight_succ x
    cases hb : x 0 with
    | false =>
      have ht : weight (fun i : Fin m => x i.succ) = h := by simpa [hb, hx] using hw.symm
      have hr := ih (fun i => x i.succ) ht
      simpa [rank, hb] using lt_of_lt_of_le hr (Nat.choose_le_succ m h)
    | true =>
      have ht : weight (fun i : Fin m => x i.succ) = h - 1 := by simp only [hb, ↓reduceIte] at hw; omega
      have hz : h ≠ 0 := by simp only [hb, ↓reduceIte] at hw; omega
      have hr := ih (fun i => x i.succ) ht
      simp only [rank, hb, ↓reduceIte]
      rw [choose_split hz]
      omega

/-- Ranking and then executing the concrete unranking algorithm returns the vector. -/
theorem unrank_rank {m h : Nat} (x : Fin m → Bool) (hx : weight x = h) :
    unrank m h (rank m h x) = x := by
  induction m generalizing h with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hw := weight_succ x
    cases hb : x 0 with
    | false =>
      have ht : weight (fun i : Fin m => x i.succ) = h := by simpa [hb, hx] using hw.symm
      have hr := rank_lt (fun i => x i.succ) ht
      have hi := ih (fun i => x i.succ) ht
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · by_cases hz : h = 0 <;> simp [rank, hb, unrank, hz, hr]
      · by_cases hz : h = 0
        · simpa [rank, hb, unrank, hz] using congrFun hi j
        · simpa [rank, hb, unrank, hz, hr] using congrFun hi j
    | true =>
      have ht : weight (fun i : Fin m => x i.succ) = h - 1 := by simp only [hb, ↓reduceIte] at hw; omega
      have hz : h ≠ 0 := by simp only [hb, ↓reduceIte] at hw; omega
      have hi := ih (fun i => x i.succ) ht
      have hn : ¬m.choose h + rank m (h - 1) (fun i => x i.succ) < m.choose h := by omega
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [rank, hb, unrank, hz, hn]
      · simpa [rank, hb, unrank, hz, hn] using congrFun hi j

/-- Concrete unranking is injective on its full valid rank interval. -/
theorem rank_unrank (m h r : Nat) (hh : h ≤ m) (hr : r < m.choose h) :
    rank m h (unrank m h r) = r := by
  induction m generalizing h r with
  | zero =>
    have he : h = 0 := by omega
    subst h
    have hre : r = 0 := by simpa using hr
    simp [rank, hre]
  | succ m ih =>
    by_cases hz : h = 0
    · subst h
      simpa [rank, unrank] using ih 0 r (by omega) (by simpa using hr)
    · by_cases hb : r < m.choose h
      · have hm : h ≤ m := Nat.le_of_not_gt (fun hgt => by
          rw [Nat.choose_eq_zero_of_lt hgt] at hb
          omega)
        simpa [rank, unrank, hz, hb] using ih h r hm hb
      · have hr' : r - m.choose h < m.choose (h - 1) := by
          rw [choose_split hz] at hr
          omega
        have hi := ih (h - 1) (r - m.choose h) (by omega) hr'
        simp only [unrank, hz, ↓reduceIte, hb, rank, Fin.cases_zero, Fin.cases_succ]
        rw [hi]
        omega

/-- The exact bijection implemented by the scheme's combinatorial unranking. -/
def unrankEquiv (m h : Nat) (hh : h ≤ m) : Fin (m.choose h) ≃ FixedWeight m h where
  toFun r := ⟨unrank m h r.val, unrank_weight m h r.val hh r.isLt⟩
  invFun x := ⟨rank m h x.val, rank_lt x.val x.property⟩
  left_inv r := Fin.ext (rank_unrank m h r.val hh r.isLt)
  right_inv x := Subtype.ext (unrank_rank x.val x.property)

@[simp] theorem unrankEquiv_apply (m h : Nat) (hh : h ≤ m) (r : Fin (m.choose h)) :
    (unrankEquiv m h hh r).val = unrank m h r.val := rfl

/-- The number of weight-h Boolean vectors is exactly the relevant binomial coefficient. -/
theorem card_fixedWeight (m h : Nat) (hh : h ≤ m) :
    Fintype.card (FixedWeight m h) = m.choose h := by
  rw [← Fintype.card_congr (unrankEquiv m h hh), Fintype.card_fin]

/-- An explicit inhabitant, so uniform fixed-weight laws also cover h=0 and m=0. -/
theorem fixedWeightNonempty (m h : Nat) (hh : h ≤ m) : Nonempty (FixedWeight m h) :=
  ⟨unrankEquiv m h hh ⟨0, Nat.choose_pos hh⟩⟩

/-- Uniform valid ranks produce the exact uniform law on all fixed-weight vectors. -/
theorem uniform_unrank (m h : Nat) (hh : h ≤ m)
    [Nonempty (Fin (m.choose h))] [Nonempty (FixedWeight m h)] :
    (uniform (Fin (m.choose h))).map (unrankEquiv m h hh) =
      uniform (FixedWeight m h) :=
  uniform_map_equiv (unrankEquiv m h hh)

/-- Ideal fixed-weight sampling viewed in the scheme's original Boolean-vector space. -/
noncomputable def fixedWeightLaw (m h : Nat) (hh : h ≤ m) :
    FiniteRealLaw (Fin m → Bool) := by
  letI := fixedWeightNonempty m h hh
  exact (uniform (FixedWeight m h)).map Subtype.val

/-- The uniform-rank law equals the ideal fixed-weight law in the original output type. -/
theorem uniform_unrank_vectors (m h : Nat) (hh : h ≤ m)
    [Nonempty (Fin (m.choose h))] :
    (uniform (Fin (m.choose h))).map (fun r => unrank m h r.val) =
      fixedWeightLaw m h hh := by
  let := fixedWeightNonempty m h hh
  apply eq_of_expect_eq
  intro f
  unfold fixedWeightLaw
  rw [← uniform_unrank m h hh]
  simp only [expect_map]
  rfl

end NuSeal.ModuloSampler

