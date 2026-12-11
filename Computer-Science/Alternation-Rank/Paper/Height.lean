import Paper.Score

namespace NPOracle

variable {n : Nat} {G : SignedDAG n}

private theorem exists_omitted {F : System n} {a b : Transcript n}
    (ha : Runs F a) (hb : Certified F b) (hne : a ≠ b) : ∃ i, Omitted a b i := by
  apply Classical.byContradiction
  intro hn
  apply hne
  suffices h : ∀ k (i : Fin n), i.val = k → a i = b i from funext fun i => h _ i rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    have hp : history a i = history b i := prefix_congr fun j hj => ih _ (by omega) j rfl
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      cases he : b i
      · exact False.elim (hn ⟨i, h, he⟩)
      · rfl
    · intro h
      exact (ha i).mpr (hp ▸ hb i i.isLt h)

theorem drop_decreases {w : Fin n → Nat} (hw : WeightEquation G w)
    {a b : Transcript n} (h : Drop G a b) : score w b + 1 ≤ score w a := by
  obtain ⟨hne, F, hF, ha, hb⟩ := h
  obtain ⟨i, hi⟩ := exists_omitted ha hb hne
  have hc := term_le_total (fun i => indicator (Omitted a b i) 1) i
  rw [indicator_true hi] at hc
  have hm := score_margin hw hF ha hb
  omega

private theorem max_true {a : Transcript n} (h : ∃ i, a i = true) :
    ∃ i, a i = true ∧ ∀ j, i.val < j.val → a j = false := by
  let xs := (List.finRange n).filter a
  obtain ⟨i, hi⟩ := h
  have hmem : i ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
  cases hm : xs.max? with
  | none =>
    have hz := List.max?_eq_none_iff.mp hm
    simp [hz] at hmem
  | some k =>
    have ⟨hk, hmax⟩ := List.max?_eq_some_iff.mp hm
    refine ⟨k, (List.mem_filter.mp hk).2, fun j hj => ?_⟩
    cases hb : a j
    · rfl
    · have := hmax j (List.mem_filter.mpr ⟨List.mem_finRange j, hb⟩)
      omega

private noncomputable def rewriteVector (G : SignedDAG n) (a : Transcript n)
    (i : Fin n) : Transcript n :=
  fun j => if j = i then false else
    @ite Bool (Derived G i j) (Classical.propDecidable _) true (a j)

private noncomputable def rewriteSystem (G : SignedDAG n) (a : Transcript n) (i : Fin n) : System n :=
  letI := Classical.propDecidable
  fun j p => if _h : Derived G i j then
    (∃ k, G.neg j k ∧ k.val = i.val ∧ p k = false) ∨
    (∃ k, G.pos j k ∧ Derived G i ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩ ∧ p k = true)
  else a j = true

private theorem step_realized (a : Transcript n) (i : Fin n)
    (hi : a i = true) (hz : ∀ j, Derived G i j → a j = false) :
    Drop G a (rewriteVector G a i) := by
  classical
  let b := rewriteVector G a i
  let F := rewriteSystem G a i
  have hbi : b i = false := by simp [b, rewriteVector]
  have hbD : ∀ j, Derived G i j → b j = true := by
    intro j hj
    have hne : j ≠ i := by have := derived_lt hj; omega
    simp [b, rewriteVector, hne, hj]
  show Drop G a b
  refine ⟨fun he => Bool.noConfusion (hi.symm.trans ((congrFun he i).trans hbi)),
    F, ?_, ?_, ?_⟩
  · intro j p q hpq hp
    by_cases hj : Derived G i j
    · simp only [F, rewriteSystem, dite_eq_left hj] at hp ⊢
      rcases hp with ⟨k, hn, he, hfalse⟩ | ⟨k, hp, hd, htrue⟩
      · refine Or.inl ⟨k, hn, he, ?_⟩
        cases hq : q k
        · rfl
        · exact False.elim (Bool.noConfusion (hfalse.symm.trans ((hpq k).2 hn hq)))
      · exact Or.inr ⟨k, hp, hd, (hpq k).1 hp htrue⟩
    · simpa [F, rewriteSystem, hj] using hp
  · intro j
    by_cases hj : Derived G i j
    · simp only [F, rewriteSystem, dite_eq_left hj, hz j hj, Bool.false_eq_true, false_iff]
      rintro (⟨k, _, he, hf⟩ | ⟨k, _, hd, ht⟩)
      · have hk : (⟨k.val, Nat.lt_trans k.isLt j.isLt⟩ : Fin n) = i := Fin.ext he
        change a ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩ = false at hf
        simp [hk, hi] at hf
      · exact Bool.noConfusion ((hz _ hd).symm.trans ht)
    · simp [F, rewriteSystem, hj]
  · intro j _ hb
    by_cases hj : Derived G i j
    · simp only [F, rewriteSystem, dite_eq_left hj]
      obtain ⟨k, hik, hn, hp⟩ := hj
      cases hp with
      | nil => exact Or.inl ⟨⟨i.val, hik⟩, hn, rfl, hbi⟩
      | snoc hjk hpath hp =>
        exact Or.inr ⟨⟨_, hjk⟩, hp, ⟨k, hik, hn, hpath⟩, hbD _ ⟨k, hik, hn, hpath⟩⟩
    · have hne : j ≠ i := by
        intro he
        subst j
        exact Bool.noConfusion (hbi.symm.trans hb)
      simpa [F, rewriteSystem, hj, b, rewriteVector, hne] using hb

theorem total_single (i : Fin n) (w : Nat) :
    total (fun j => indicator (j = i) w) = w := by
  unfold total
  have hm := List.mem_finRange i
  have hd := List.nodup_finRange n
  generalize List.finRange n = xs at hm hd ⊢
  induction xs with
  | nil => simp at hm
  | cons j xs ih =>
    have ⟨hn, hd'⟩ := List.nodup_cons.mp hd
    by_cases he : j = i
    · subst j
      have hz : (xs.map (fun j => indicator (j = i) w)).sum = 0 := by
        apply List.sum_eq_zero_iff_forall_eq_nat.mpr
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact indicator_false fun h => hn (h ▸ hj)
      rw [List.map_cons, List.sum_cons, hz, indicator_true rfl, Nat.add_zero]
    · have hx : i ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm he)
      simp [indicator_false he, ih hx hd']

private theorem step_weight {w : Fin n → Nat} (hw : WeightEquation G w)
    (a : Transcript n) (i : Fin n) (hi : a i = true)
    (hz : ∀ j, Derived G i j → a j = false) :
    score w (rewriteVector G a i) + 1 = score w a := by
  let b := rewriteVector G a i
  have ho : (fun j => indicator (Omitted a b j) (w j)) =
      (fun j => indicator (j = i) (w i)) := by
    funext j
    by_cases he : j = i
    · subst j
      simp [b, rewriteVector, Omitted, hi, indicator]
    · by_cases hd : Derived G i j
      · simp [b, rewriteVector, Omitted, he, hd, hz j hd, indicator]
      · cases hj : a j <;> simp [b, rewriteVector, Omitted, he, hd, hj, indicator]
  have hs : (fun j => indicator (Spurious a b j) (w j)) =
      (fun j => indicator (Derived G i j) (w j)) := by
    funext j
    by_cases he : j = i
    · subst j
      have hd : ¬ Derived G i i := fun h => Nat.lt_irrefl _ (derived_lt h)
      simp [b, rewriteVector, Spurious, hi, hd, indicator]
    · by_cases hd : Derived G i j
      · simp [b, rewriteVector, Spurious, he, hd, hz j hd, indicator]
      · cases hj : a j <;> simp [b, rewriteVector, Spurious, he, hd, hj, indicator]
  have h := score_balance w a b
  rw [ho, total_single, hs] at h
  have hwi := hw i
  change score w b + 1 = score w a
  omega

private theorem tight_chain_aux {w : Fin n → Nat} (hw : WeightEquation G w)
    (k : Nat) (a : Transcript n) (hk : score w a = k) :
    DropChain G k a (fun _ => false) := by
  classical
  induction k generalizing a with
  | zero =>
    suffices h : a = fun _ => false from h ▸ .nil _
    funext i
    cases hi : a i
    · rfl
    · have ht := term_le_total (fun j => if a j then w j else 0) i
      have hwpos := weight_pos hw i
      simp [hi] at ht
      change score w a = 0 at hk
      change w i ≤ score w a at ht
      omega
  | succ k ih =>
    have hn : ∃ i, a i = true := by
      apply Classical.byContradiction
      intro h
      have ha : a = fun _ => false := by
        funext i
        cases hi : a i
        · rfl
        · exact False.elim (h ⟨i, hi⟩)
      simp [ha, score, total_zero] at hk
    obtain ⟨i, hi, hmax⟩ := max_true hn
    have hz : ∀ j, Derived G i j → a j = false := fun j hd => hmax j (derived_lt hd)
    have he := step_weight hw a i hi hz
    exact .cons (step_realized a i hi hz) (ih _ (by omega))

theorem tight_chain {w : Fin n → Nat} (hw : WeightEquation G w) :
    DropChain G (total w) (fun _ => true) (fun _ => false) :=
  tight_chain_aux hw _ _ rfl

theorem universal_chain_gap {s : Transcript n → Int} (hs : UniversalScore G s)
    {k : Nat} {a b : Transcript n} (hc : DropChain G k a b) : s b + k ≤ s a := by
  induction hc with
  | nil => simp
  | cons hd _ ih =>
    have ht := hs _ _ hd
    omega

theorem height_exact {w : Fin n → Nat} (hw : WeightEquation G w) :
    DropChain G (total w) (fun _ => true) (fun _ => false) ∧
    (∀ k a b, DropChain G k a b → k ≤ total w) ∧
    UniversalScore G (fun x => (score w x : Int)) ∧
    (∀ s, UniversalScore G s → ∀ lo hi : Int, (∀ x, lo ≤ s x ∧ s x ≤ hi) →
      (total w : Int) ≤ hi - lo) := by
  have hscore : UniversalScore G (fun x => (score w x : Int)) := by
    intro a b h
    have hm := drop_decreases hw h
    change (score w b : Int) < (score w a : Int)
    omega
  refine ⟨tight_chain hw, ?_, hscore, ?_⟩
  · intro k a b hc
    have h := universal_chain_gap hscore hc
    have ht := score_le_weight w a
    change (score w b : Int) + k ≤ (score w a : Int) at h
    omega
  · intro s hs lo hi hb
    have h := universal_chain_gap hs (tight_chain hw)
    have hl := (hb (fun _ => false)).1
    have hh := (hb (fun _ => true)).2
    omega

end NPOracle
