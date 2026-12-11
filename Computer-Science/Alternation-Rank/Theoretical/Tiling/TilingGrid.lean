import Theoretical.Tiling.TilingModel
import Theoretical.Machines.Core.FiniteMaximum
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle

namespace GridTiling

variable {w d : Nat}

theorem index_bound (c : Cell w) : index c < 2 ^ (w + w) := by
  have hrow := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt c.1.isLt)
  have hcol := c.2.isLt
  rw [Nat.succ_mul] at hrow
  rw [index, Nat.pow_add]
  omega

private theorem earlier_row {x y : Cell w} (h : x.1.val < y.1.val) : index x < index y := by
  have hrow := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt h)
  have hcol := x.2.isLt
  rw [Nat.succ_mul] at hrow
  unfold index
  omega

theorem index_injective : Function.Injective (index (w := w)) := by
  intro x y h
  have hr : x.1 = y.1 := by
    apply Fin.ext
    rcases Nat.lt_trichotomy x.1.val y.1.val with hl | he | hg
    · exact (Nat.ne_of_lt (earlier_row hl) h).elim
    · exact he
    · exact (Nat.ne_of_lt (earlier_row hg) h.symm).elim
  refine Prod.ext hr (Fin.ext ?_)
  unfold index at h
  rw [hr] at h
  omega

theorem oriented_order {v : Bool} {x y : Cell w} (h : oriented v x y) : index x < index y := by
  cases v
  · obtain ⟨hr, hc⟩ := h
    unfold index
    rw [hr]
    omega
  · exact earlier_row (by have hh := h.2; omega)

private theorem oriented_source_unique {v : Bool} {x y z : Cell w}
    (h₁ : oriented v x z) (h₂ : oriented v y z) : x = y := by
  cases v
  · exact Prod.ext (h₁.1.trans h₂.1.symm) (Fin.ext (by have := h₁.2; have := h₂.2; omega))
  · exact Prod.ext (Fin.ext (by have := h₁.2; have := h₂.2; omega)) (h₁.1.trans h₂.1.symm)

private theorem oriented_target_unique {v : Bool} {x y z : Cell w}
    (h₁ : oriented v x y) (h₂ : oriented v x z) : y = z := by
  cases v
  · exact Prod.ext (h₁.1.symm.trans h₂.1) (Fin.ext (by have := h₁.2; have := h₂.2; omega))
  · exact Prod.ext (Fin.ext (by have := h₁.2; have := h₂.2; omega)) (h₁.1.symm.trans h₂.1)

private theorem matching_no_adjacent {T : Instance w d} {m : Matching} {a b c : Cell w}
    (hab : matchingEdge T m a b) (hbc : matchingEdge T m b c) : False := by
  have hpar := hab.2.2.2.trans hbc.2.2.2.symm
  have step : axisCoordinate m.1 b = axisCoordinate m.1 a + 1 := by
    obtain ⟨vert, parity⟩ := m
    cases vert
    · exact hab.2.2.1.2.symm
    · exact hab.2.2.1.2.symm
  rw [step] at hpar
  have ha : axisCoordinate m.1 a % 2 = 0 ∨ axisCoordinate m.1 a % 2 = 1 := by omega
  rcases ha with h | h
  · have hs : (axisCoordinate m.1 a + 1) % 2 = 1 := by omega
    simp [h, hs] at hpar
  · have hs : (axisCoordinate m.1 a + 1) % 2 = 0 := by omega
    simp [h, hs] at hpar

/-- The parity split makes each of the four classes a matching. -/
theorem matching_incident_unique {T : Instance w d} {m : Matching} {c : Cell w}
    {e e' : Cell w × Cell w}
    (he : matchingEdge T m e.1 e.2) (he' : matchingEdge T m e'.1 e'.2)
    (hc : c = e.1 ∨ c = e.2) (hc' : c = e'.1 ∨ c = e'.2) : e = e' := by
  rcases hc with ha | hb
  · rcases hc' with ha' | hb'
    · have hsrc := ha.symm.trans ha'
      exact Prod.ext hsrc (oriented_target_unique he.2.2.1 (hsrc.symm ▸ he'.2.2.1))
    · have hcross := hb'.symm.trans ha
      exact (matching_no_adjacent he' (hcross.symm ▸ he)).elim
  · rcases hc' with ha' | hb'
    · have hcross := ha'.symm.trans hb
      exact (matching_no_adjacent he (hcross ▸ he')).elim
    · have htgt := hb.symm.trans hb'
      exact Prod.ext (oriented_source_unique he.2.2.1 (htgt.symm ▸ he'.2.2.1)) htgt

theorem incident_spec (T : Instance w d) (m : Matching) (c : Cell w) (e : Cell w × Cell w) :
    incident T m c = some e ↔ matchingEdge T m e.1 e.2 ∧ (c = e.1 ∨ c = e.2) := by
  classical
  unfold incident
  split
  · rename_i hex
    obtain ⟨hfound, hmem⟩ := Classical.choose_spec hex
    constructor
    · intro he
      have h := Option.some.inj he
      exact h ▸ ⟨hfound, hmem⟩
    · rintro ⟨hedge, hcontains⟩
      exact congrArg some (matching_incident_unique hfound hedge hmem hcontains)
  · rename_i hn
    constructor
    · intro h
      cases h
    · intro he
      exact (hn ⟨e, he⟩).elim

theorem matching_keys_iff {T : Instance w d} {m : Matching} {x y : Cell w} (hxy : index x < index y) :
    matchingKey T m x = matchingKey T m y ↔ matchingEdge T m x y := by
  constructor
  · intro he
    unfold matchingKey at he
    cases hx : incident T m x <;> cases hy : incident T m y <;> rw [hx, hy] at he
    · exact (Nat.ne_of_lt hxy (congrArg (index ∘ Prod.snd) he)).elim
    · exact Bool.noConfusion (congrArg Prod.fst he)
    · exact Bool.noConfusion (congrArg Prod.fst he)
    · rename_i e e'
      obtain ⟨hE, hxmem⟩ := (incident_spec T m x e).mp hx
      obtain ⟨hE', hymem⟩ := (incident_spec T m y e').mp hy
      have heq : e = e' := by
        have hsrc : e.1 = e'.1 := congrArg Prod.snd he
        exact Prod.ext hsrc (oriented_target_unique hE.2.2.1 (hsrc.symm ▸ hE'.2.2.1))
      subst e'
      rcases hxmem with rfl | rfl <;> rcases hymem with rfl | rfl
      · exact (Nat.lt_irrefl _ hxy).elim
      · exact hE
      · exact (Nat.lt_asymm hxy (oriented_order hE.2.2.1)).elim
      · exact (Nat.lt_irrefl _ hxy).elim
  · intro h
    have hx := (incident_spec T m x (x, y)).mpr ⟨h, Or.inl rfl⟩
    have hy := (incident_spec T m y (x, y)).mpr ⟨h, Or.inr rfl⟩
    simp [matchingKey, hx, hy]

theorem matching_covers_neighbor {T : Instance w d} {x y : Cell w} (hx : inside T x) (hy : inside T y)
    {vertical : Bool} (h : oriented vertical x y) :
    ∃ m : Matching, m.1 = vertical ∧ matchingEdge T m x y :=
  ⟨(vertical, axisCoordinate vertical x % 2 == 1), rfl, hx, hy, h, rfl⟩

theorem partial_count_bound {T : Instance w d} {k : Nat} (h : PartialCount T k) :
    k ≤ T.side * T.side := by
  obtain ⟨v, hv, hrel⟩ := h
  let pos (i : Fin k) : Fin T.side × Fin T.side :=
    (⟨(v i).cell.1.val, (hv i).1.1⟩, ⟨(v i).cell.2.val, (hv i).1.2⟩)
  have hinj : Function.Injective pos := by
    intro i j he
    have hc : (v i).cell = (v j).cell := Prod.ext
      (Fin.ext (congrArg (fun p => p.1.val) he)) (Fin.ext (congrArg (fun p => p.2.val) he))
    rcases Nat.lt_trichotomy i.val j.val with hl | he | hr
    · exact (Nat.ne_of_lt (hrel i j hl).1 (congrArg index hc)).elim
    · exact Fin.ext he
    · exact (Nat.ne_of_lt (hrel j i hr).1 (congrArg index hc.symm)).elim
  simpa using Fintype.card_le_of_injective pos hinj

theorem max_partial_exists (T : Instance w d) : ∃ k, MaxPartialCount T k := by
  have zero : PartialCount T 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨k, h, _, hmax⟩ := largestBelow (PartialCount T) (T.side * T.side) 0 (Nat.zero_le _) zero
  exact ⟨k, h, fun l hl => hmax l hl (partial_count_bound hl)⟩

private theorem enumerated_order {T : Instance w d} {x y : Site T}
    (h : (finProdFinEquiv x).val < (finProdFinEquiv y).val) :
    index (embedSite T x) < index (embedSite T y) := by
  change x.2.val + T.side * x.1.val < y.2.val + T.side * y.1.val at h
  rw [Nat.mul_comm T.side x.1.val, Nat.mul_comm T.side y.1.val,
    Nat.add_comm x.2.val, Nat.add_comm y.2.val] at h
  rcases Nat.lt_trichotomy x.1.val y.1.val with hl | he | hh
  · exact earlier_row hl
  · have hfirst : (embedSite T x).1 = (embedSite T y).1 := Fin.ext he
    unfold index
    rw [hfirst]
    have hcol : x.2.val < y.2.val := by rw [he] at h; omega
    exact Nat.add_lt_add_left hcol _
  · have hm := Nat.mul_le_mul_right T.side (Nat.succ_le_of_lt hh)
    have hy := y.2.isLt
    rw [Nat.succ_mul] at hm
    omega

theorem full_iff_maximal_size (T : Instance w d) :
    FullTiling T ↔ PartialCount T (T.side * T.side) := by
  constructor
  · rintro ⟨label, hcorner, hrel⟩
    let position (i : Fin (T.side * T.side)) : Site T := finProdFinEquiv.symm i
    let v (i : Fin (T.side * T.side)) : Selection w d := ⟨embedSite T (position i), label (position i)⟩
    refine ⟨v, fun i => ⟨⟨(position i).1.isLt, (position i).2.isLt⟩, hcorner _⟩, ?_⟩
    intro i j hij
    refine ⟨enumerated_order ?_, fun axis h => hrel axis _ _ h⟩
    have hi : finProdFinEquiv (position i) = i := finProdFinEquiv.apply_symm_apply _
    have hj : finProdFinEquiv (position j) = j := finProdFinEquiv.apply_symm_apply _
    rw [hi, hj]
    exact hij
  · rintro ⟨v, hv, hrel⟩
    let site (i : Fin (T.side * T.side)) : Site T :=
     (⟨(v i).cell.1.val, (hv i).1.1⟩, ⟨(v i).cell.2.val, (hv i).1.2⟩)
    have place (i) : embedSite T (site i) = (v i).cell := rfl
    have strict (i j : Fin (T.side * T.side)) (hij : i < j) :
        index (embedSite T (site i)) < index (embedSite T (site j)) := by
      rw [place, place]
      exact (hrel _ _ hij).1
    have inj : Function.Injective site := by
      intro i j he
      rcases Nat.lt_trichotomy i.val j.val with hl | heq | hg
      · exact (Nat.ne_of_lt (strict i j hl) (congrArg (index ∘ embedSite T) he)).elim
      · exact Fin.ext heq
      · exact (Nat.ne_of_lt (strict j i hg) (congrArg (index ∘ embedSite T) he.symm)).elim
    have bij := (Fintype.bijective_iff_injective_and_card site).mpr ⟨inj, by simp⟩
    let loc := Equiv.ofBijective site bij
    let addr (p : Site T) := loc.symm p
    have addr_cell (p : Site T) : (v (addr p)).cell = embedSite T p := by
      have he : site (addr p) = p := loc.apply_symm_apply p
      rw [← place, he]
    refine ⟨fun p => (v (addr p)).tile, ?_, ?_⟩
    · intro p hp
      apply (hv (addr p)).2
      rwa [addr_cell]
    · intro axis p q hpq
      have hn : index (v (addr p)).cell < index (v (addr q)).cell := by
        rw [addr_cell, addr_cell]
        exact oriented_order hpq
      have ha : addr p < addr q := by
        rcases Nat.lt_trichotomy (addr p).val (addr q).val with hl | he | hh
        · exact hl
        · exact (Nat.ne_of_lt hn (congrArg (fun i => index (v i).cell) (Fin.ext he))).elim
        · exact (Nat.lt_asymm hn (hrel _ _ hh).1).elim
      apply (hrel _ _ ha).2 axis
      rwa [addr_cell, addr_cell]

end GridTiling

end NPOracle
