import Paper.GraphFamilies
import Theoretical.Machines.Core.ClockedModel

namespace NPOracle

namespace ClockedLayout

variable {c f a : Nat}

@[simp] theorem clock_assemble (u : Transcript c) (v : Transcript f) (w : Transcript a) :
    clock (assemble u v w) = u := by
  funext i
  simp [clock, assemble]

@[simp] theorem features_assemble (u : Transcript c) (v : Transcript f) (w : Transcript a) :
    features (assemble u v w) = v := by
  funext i
  simp [features, assemble]

@[simp] theorem replies_assemble (u : Transcript c) (v : Transcript f) (w : Transcript a) :
    replies (assemble u v w) = w := by
  funext i
  simp [replies, assemble]

private theorem pos_clock_empty (guard : Fin a → Fin f → Prop) (i : Fin c)
    (j : Fin i.val) : ¬ (graph (c := c) guard).pos (clockSlot a f i) j := by
  rintro ⟨r, _, h, _, _⟩
  have he := congrArg Fin.val h
  change i.val = c + (f + r.val) at he
  omega

private theorem clock_local (guard : Fin a → Fin f → Prop)
    (i : Fin c) (x y : Trace c f a) :
    LocalLE (graph guard) (clockSlot a f i) (history x (clockSlot a f i)) (history y (clockSlot a f i)) ↔
    LocalLE (CompleteNegative c) i (history (clock x) i) (history (clock y) i) := by
  constructor
  · intro h j
    have hj : j.val < c := Nat.lt_trans j.isLt i.isLt
    refine ⟨fun e => e.elim, fun _ hy => (h j).2 ?_ hy⟩
    exact Or.inl ⟨hj, by have := i.isLt; change i.val < c + f; omega⟩
  · intro h j
    refine ⟨fun he => (pos_clock_empty guard i j he).elim, fun _ hy => (h j).2 trivial hy⟩

private theorem pos_feature_empty (guard : Fin a → Fin f → Prop) (i : Fin f)
    (j : Fin (featureSlot c a i).val) :
    ¬ (graph (c := c) guard).pos (featureSlot c a i) j := by
  rintro ⟨r, _, h, _, _⟩
  have he := congrArg Fin.val h
  change c + i.val = c + (f + r.val) at he
  omega

private theorem feature_local (guard : Fin a → Fin f → Prop)
    (i : Fin f) (x y : Trace c f a) :
    LocalLE (graph guard) (featureSlot c a i) (history x (featureSlot c a i))
      (history y (featureSlot c a i)) ↔
      ∀ j : Fin c, clock y j = true → clock x j = true := by
  constructor
  · intro h j hj
    let p : Fin (featureSlot c a i).val := ⟨j.val, by have := j.isLt; change j.val < c + i.val; omega⟩
    apply (h p).2 _ hj
    exact Or.inl ⟨j.isLt, by change c + i.val < c + f; omega⟩
  · intro h p
    refine ⟨fun hpos => (pos_feature_empty guard i p hpos).elim, ?_⟩
    intro hneg hy
    rcases hneg with ⟨hp, _⟩ | hp
    · exact h ⟨p.val, hp⟩ hy
    · exact (pos_feature_empty guard i p hp).elim

private theorem reply_local (guard : Fin a → Fin f → Prop)
    (i : Fin a) (x y : Trace c f a) :
    LocalLE (graph guard) (replySlot c f i) (history x (replySlot c f i))
      (history y (replySlot c f i)) ↔
      ∀ j : Fin f, guard i j → features x j = features y j := by
  constructor
  · intro h j hj
    let p : Fin (replySlot c f i).val :=
      ⟨(featureSlot c a j).val, by change c + j.val < c + (f + i.val); omega⟩
    have hpos : (graph guard).pos (replySlot c f i) p := ⟨i, j, rfl, rfl, hj⟩
    exact Bool.eq_iff_iff.mpr ⟨(h p).1 hpos, (h p).2 (Or.inr hpos)⟩
  · intro h p
    have eqAt (hr : (graph guard).pos (replySlot c f i) p) :
        history x (replySlot c f i) p = history y (replySlot c f i) p := by
      obtain ⟨i', j, hu, hv, hj⟩ := hr
      have hi : i' = i := by
        apply Fin.ext
        have he := congrArg Fin.val hu
        change c + (f + i.val) = c + (f + i'.val) at he
        omega
      have hp : (⟨p.val, Nat.lt_trans p.isLt (replySlot c f i).isLt⟩ : Fin (c + (f + a))) =
          featureSlot c a j := Fin.ext hv
      change x _ = y _
      rw [hp]
      exact h j (hi ▸ hj)
    refine ⟨fun hp => fun hc => (eqAt hp).symm ▸ hc, ?_⟩
    intro hn hc
    rcases hn with ⟨_, hn⟩ | hp
    · change c + (f + i.val) < c + f at hn
      omega
    · exact (eqAt hp) ▸ hc

private theorem clock_equal_of_no_rise {x y : Transcript c}
    (hc : binaryValue x ≤ binaryValue y) (hback : ∀ p, y p = true → x p = true) :
    x = y := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨p, hdiff, hpre⟩ := first_disagreement hne
  cases hx : x p <;> cases hy : y p
  · exact hdiff (hx.trans hy.symm)
  · exact Bool.noConfusion (hx.symm.trans (hback p hy))
  · have hlt := binary_rises hy hx hpre.symm
    omega
  · exact hdiff (hx.trans hy.symm)

theorem compatible_iff (guard : Fin a → Fin f → Prop) (x y : Trace c f a) :
    Compatible (graph guard) x y ↔
      (binaryValue (clock x) ≤ binaryValue (clock y)) ∧
      (clock x = clock y → ∀ i, features x i = true → features y i = true) ∧
      (∀ i, (∀ j, guard i j → features x j = features y j) → replies x i = true → replies y i = true) := by
  constructor
  · intro h
    refine ⟨(complete_negative_compatible _ _).mp ?_, ?_, ?_⟩
    · intro i hi hl
      exact h (clockSlot a f i) hi ((clock_local guard i x y).mpr hl)
    · intro hc i hi
      apply h (featureSlot c a i) hi
      exact (feature_local guard i x y).mpr fun j hj => hc.symm ▸ hj
    · intro i hf hi
      exact h (replySlot c f i) hi ((reply_local guard i x y).mpr hf)
  · rintro ⟨hc, hf, hr⟩
    intro i
    refine Fin.addCases ?_ (Fin.addCases ?_ ?_) i
    · intro j hj hl
      exact (complete_negative_compatible _ _).mpr hc j hj ((clock_local guard j x y).mp hl)
    · intro j hj hl
      apply hf _ j hj
      exact clock_equal_of_no_rise hc ((feature_local guard j x y).mp hl)
    · intro j hj hl
      exact hr j ((reply_local guard j x y).mp hl) hj

private theorem guard_compare (guard : Fin a → Fin f → Prop) (extra : Fin a → Fin c → Prop)
    (i : Fin (c + (f + a))) (p q : History i) :
    LocalLE (graphWithClockGuards guard extra) i p q ↔
      LocalLE (graph guard) i p q ∧ ∀ j, clockGuardEdge extra i j → p j = q j := by
  constructor
  · intro h
    exact ⟨fun j => ⟨fun hp => (h j).1 (Or.inl hp), fun hn => (h j).2 (Or.inl hn)⟩,
      fun j he => Bool.eq_iff_iff.mpr ⟨(h j).1 (Or.inr he), (h j).2 (Or.inr he)⟩⟩
  · rintro ⟨h, he⟩ j
    constructor
    · rintro (hp | hp)
      · exact (h j).1 hp
      · exact fun ht => he j hp ▸ ht
    · rintro (hn | hn)
      · exact (h j).2 hn
      · exact fun ht => (he j hn).symm ▸ ht

private theorem before_reply_no_guard (extra : Fin a → Fin c → Prop)
    (i : Fin (c + (f + a))) (hi : i.val < c + f) (j : Fin i.val) :
    ¬ clockGuardEdge extra i j := by
  rintro ⟨r, _, he, _, _⟩
  have hn := congrArg Fin.val he
  change i.val = c + (f + r.val) at hn
  omega

private theorem reply_clock_guards (extra : Fin a → Fin c → Prop) (i : Fin a) (x y : Trace c f a) :
    (∀ p, clockGuardEdge extra (replySlot c f i) p →
        history x (replySlot c f i) p = history y (replySlot c f i) p) ↔
      ∀ j, extra i j → clock x j = clock y j := by
  constructor
  · intro h j hj
    let p : Fin (replySlot c f i).val := ⟨j.val, by
      change j.val < c + (f + i.val)
      have := j.isLt
      omega⟩
    exact h p ⟨i, j, rfl, rfl, hj⟩
  · intro h p hp
    obtain ⟨i', j, hu, hv, hg⟩ := hp
    have hi : i' = i := by
      apply Fin.ext
      have he := congrArg Fin.val hu
      change c + (f + i.val) = c + (f + i'.val) at he
      omega
    have hval : (⟨p.val, Nat.lt_trans p.isLt (replySlot c f i).isLt⟩ : Fin (c + (f + a))) =
      clockSlot a f j := Fin.ext hv
    change x _ = y _
    rw [hval]
    exact h j (hi ▸ hg)

theorem compatible_iff_clock_guards (guard : Fin a → Fin f → Prop) (extra : Fin a → Fin c → Prop)
    (x y : Trace c f a) :
    Compatible (graphWithClockGuards guard extra) x y ↔
      (binaryValue (clock x) ≤ binaryValue (clock y)) ∧
      (clock x = clock y → ∀ i, features x i = true → features y i = true) ∧
      (∀ i, (∀ j, guard i j → features x j = features y j) →
        (∀ j, extra i j → clock x j = clock y j) → replies x i = true → replies y i = true) := by
  have base_before (i : Fin (c + (f + a))) (hi : i.val < c + f) :
      LocalLE (graph guard) i (history x i) (history y i) →
      LocalLE (graphWithClockGuards guard extra) i (history x i) (history y i) := fun h =>
    (guard_compare guard extra i _ _).mpr ⟨h, fun j hj => (before_reply_no_guard extra i hi j hj).elim⟩
  constructor
  · intro h
    refine ⟨(complete_negative_compatible _ _).mp ?_, ?_, ?_⟩
    · intro i hi hl
      have hb : (clockSlot a f i).val < c + f := by
        change i.val < c + f
        have := i.isLt
        omega
      exact h _ hi (base_before _ hb ((clock_local guard i x y).mpr hl))
    · intro he i hx
      have hb : (featureSlot c a i).val < c + f := by
        change c + i.val < c + f
        have := i.isLt
        omega
      apply h _ hx (base_before _ hb ((feature_local guard i x y).mpr _))
      intro j hj
      exact he.symm ▸ hj
    · intro i hf hclk hx
      exact h _ hx ((guard_compare guard extra _ _ _).mpr
        ⟨(reply_local guard i x y).mpr hf, (reply_clock_guards extra i x y).mpr hclk⟩)
  · rintro ⟨hc, hf, hr⟩ i
    refine Fin.addCases ?_ (Fin.addCases ?_ ?_) i
    · intro j hj hl
      have hbase := ((guard_compare guard extra _ _ _).mp hl).1
      exact (complete_negative_compatible _ _).mpr hc j hj ((clock_local guard j x y).mp hbase)
    · intro j hj hl
      have hbase := ((guard_compare guard extra _ _ _).mp hl).1
      apply hf _ j hj
      exact clock_equal_of_no_rise hc ((feature_local guard j x y).mp hbase)
    · intro j hj hl
      obtain ⟨hbase, hextra⟩ := (guard_compare guard extra _ _ _).mp hl
      exact hr j ((reply_local guard j x y).mp hbase) ((reply_clock_guards extra j x y).mp hextra) hj

end ClockedLayout

end NPOracle
