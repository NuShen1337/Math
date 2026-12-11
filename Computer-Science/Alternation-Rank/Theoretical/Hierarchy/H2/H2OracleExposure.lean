import Theoretical.Hierarchy.H2.H2ClosureModel

/-!
A finite information bound for adaptive oracle computations with advice.
A query can reveal an entire certificate. Revealing one more certificate
costs a choice of one location in the simulated transcript. This bound
does not assume independence between the oracle answers and the labelled
problem the machine is trying to solve.
-/

namespace NPOracle.H2Closure.Exposure

open Finset

abbrev Word := List Bool
abbrev Answers := Word → Bool

variable {K B T Y : Type} (q : K → Answers → Finset Word) (base : Answers)

def extend (s : Finset Word) (w : Word) : Bool :=
  base w || decide (w ∈ s)

private def next (a : K) (s : Finset Word) : Finset (Finset Word) :=
  insert s ((q a (extend base s)).image fun w => insert w s)

private def reach (a : K) : Nat → Finset (Finset Word)
  | 0 => {∅}
  | k+1 => (reach a k).biUnion (next q base a)

private theorem reach_card {M : Nat} (bound : ∀ a g, (q a g).card + 1 ≤ M)
    (a : K) (k : Nat) : (reach q base a k).card ≤ M ^ k := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [reach, pow_succ]
    refine card_biUnion_le.trans ?_
    have step (s : Finset Word) : (next q base a s).card ≤ M :=
      (card_insert_le ..).trans ((Nat.add_le_add_right card_image_le 1).trans (bound a _))
    exact (sum_le_card_nsmul _ _ M (fun s _ => step s)).trans
      (Nat.mul_le_mul_right _ ih)

def Learned (g : Answers) (s : Finset Word) :=
  ∀ w ∈ s, base w = false ∧ g w = true

def Checked (a : K) (g : Answers) (s : Finset Word) :=
  ∀ w ∈ q a (extend base s), extend base s w = g w

/-- Only questions on the simulated run matter, even for adaptive queries. -/
private theorem expose (a : K) (g : Answers) (more : ∀ w, base w = true → g w = true)
    (k : Nat) : ∃ s ∈ reach q base a k, Learned base g s ∧
      (s.card = k ∨ Checked q base a g s) := by
  induction k with
  | zero => exact ⟨∅, by simp [reach], by simp [Learned], .inl rfl⟩
  | succ k ih =>
    obtain ⟨s, hs, good, step⟩ := ih
    rw [reach]
    by_cases agree : Checked q base a g s
    · exact ⟨s, mem_biUnion.mpr ⟨s, hs, mem_insert_self ..⟩, good, .inr agree⟩
    have eq := step.resolve_right agree
    unfold Checked at agree
    push Not at agree
    obtain ⟨w, hw, ne⟩ := agree
    have fresh : w ∉ s := fun h => ne (by simp [extend, h, (good w h).2])
    have hb : base w = false := by
      apply Bool.eq_false_iff.mpr
      intro pos
      exact ne (by simp [extend, pos, more w pos])
    have hg : g w = true := by simpa [extend, hb, fresh] using ne
    refine ⟨insert w s, mem_biUnion.mpr ⟨s, hs,
      mem_insert_of_mem (mem_image.mpr ⟨w, hw, rfl⟩)⟩, ?_, .inl (by rw [card_insert_of_notMem fresh, eq])⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | old
    · exact ⟨hb, hg⟩
    exact good x old

open scoped Classical in
private theorem count_agreements [Fintype B] [Fintype T]
    (addr : Word → B) (token : Word → T) (s : Finset Word)
    (inj : Set.InjOn addr ↑s) :
    #{σ : B → T | ∀ w ∈ s, σ (addr w) = token w} * Fintype.card T ^ s.card ≤
      Fintype.card (B → T) := by
  let F := {σ : B → T // ∀ w ∈ s, σ (addr w) = token w}
  let write (x : F × (s → T)) (b : B) :=
    if hb : ∃ w : s, addr w = b then x.2 hb.choose else x.1.val b
  have exactly (x : F × (s → T)) (u : s) : write x (addr u) = x.2 u := by
    have h : ∃ w : s, addr w = addr u := ⟨u,rfl⟩
    have e : h.choose = u := Subtype.ext (inj h.choose.property u.property h.choose_spec)
    simp only [write, dite_eq_left h, e]
  have faithful : Function.Injective write := by
    intro x y eq
    apply Prod.ext
    · refine Subtype.ext (funext fun b => ?_)
      by_cases h : ∃ w : s, addr w = b
      · obtain ⟨w, rfl⟩ := h
        exact (x.1.property w w.property).trans (y.1.property w w.property).symm
      simpa only [write, dite_eq_right h] using congrFun eq b
    exact funext fun u => (exactly x u).symm.trans (by rw [eq, exactly])
  simpa only [F, Fintype.card_prod, Fintype.card_fun (α := ↥s), Fintype.card_coe,
    Fintype.card_subtype] using Fintype.card_le_of_injective write faithful

private theorem reach_le {a : K} {s : Finset Word} {k : Nat}
    (hs : s ∈ reach q base a k) : s.card ≤ k := by
  induction k generalizing s with
  | zero => simp [reach] at hs; simp [hs]
  | succ k ih =>
    rw [reach, mem_biUnion] at hs
    obtain ⟨u, hu, hv⟩ := hs
    rcases mem_insert.mp hv with rfl | h
    · exact Nat.le_succ_of_le (ih hu)
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact (card_insert_le ..).trans (Nat.succ_le_succ (ih hu))

/-- Select a label table and a certificate table simultaneously. For every
key there is an indistinguishable run that uses fewer than k new positive
answers and predicts the wrong table. The actual oracle g can depend on
both tables in an arbitrary way subject to the three consistency clauses. -/
theorem avoid [Fintype K] [Fintype B] [Fintype T] [Nonempty T] [Fintype Y]
    (addr : Word → B) (token : Word → T) (guess : K → Answers → Y)
    {M k : Nat} (bound : ∀ a g, (q a g).card + 1 ≤ M)
    (few : Fintype.card K * M ^ k < Fintype.card T ^ k)
    (small : Fintype.card K * M ^ k < Fintype.card Y) :
    ∃ (σ : B → T) (y : Y), ∀ g : Answers,
      (∀ w, base w = true → g w = true) →
      (∀ w, base w = false → g w = true → σ (addr w) = token w) →
      (∀ u v, base u = false → g u = true → base v = false → g v = true →
        addr u = addr v → u = v) →
      ∀ a, ∃ s : Finset Word, s.card < k ∧ Learned base g s ∧ Checked q base a g s ∧
        guess a (extend base s) ≠ y := by
  classical
  let paths := univ.biUnion fun a : K => (reach q base a k).image (Prod.mk a)
  have bd : paths.card ≤ Fintype.card K * M ^ k := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_card_nsmul (univ : Finset K)
      (fun a => ((reach q base a k).image (Prod.mk a)).card) (M^k)
      (fun a _ => card_image_le.trans (reach_card q base bound a k))
  have small' : (paths.image fun x => guess x.1 (extend base x.2)).card <
      (univ : Finset Y).card := by
    rw [card_univ]
    exact card_image_le.trans_lt (bd.trans_lt small)
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card small'
  let large := paths.filter fun z => z.2.card = k ∧ Set.InjOn addr ↑z.2
  let fits (z : K × Finset Word) := univ.filter fun σ : B → T =>
    ∀ w ∈ z.2, σ (addr w) = token w
  have count (z) (hz : z ∈ large) : (fits z).card * Fintype.card T ^ k ≤
      Fintype.card (B → T) := by
    obtain ⟨_, size, inj⟩ := mem_filter.mp hz
    rw [← size]
    exact count_agreements addr token z.2 inj
  have tiny : (large.biUnion fits).card < (univ : Finset (B → T)).card := by
    rw [card_univ]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (Fintype.card T ^ k))
    have le : large.card ≤ paths.card := card_filter_le ..
    calc
      _ ≤ (∑ z ∈ large, (fits z).card) * Fintype.card T ^ k :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ large.card * Fintype.card (B → T) := by
        rw [sum_mul]
        exact sum_le_card_nsmul _ _ _ count
      _ < _ := by
        rw [mul_comm (Fintype.card (B → T))]
        exact Nat.mul_lt_mul_of_pos_right (le.trans_lt (bd.trans_lt few)) Fintype.card_pos
  obtain ⟨σ, _, absent⟩ := exists_mem_notMem_of_card_lt_card tiny
  refine ⟨σ, y, fun g more matchT unique a => ?_⟩
  obtain ⟨s, hs, learn, step⟩ := expose q base a g more k
  have path : (a,s) ∈ paths := mem_biUnion.mpr ⟨a, mem_univ a, mem_image.mpr ⟨s, hs, rfl⟩⟩
  have ne : s.card ≠ k := by
    intro eq
    have inj : Set.InjOn addr ↑s := fun u hu v hv =>
      unique u v (learn u hu).1 (learn u hu).2 (learn v hv).1 (learn v hv).2
    exact absent (mem_biUnion.mpr ⟨(a,s), mem_filter.mpr ⟨path,eq,inj⟩,
      mem_filter.mpr ⟨mem_univ σ, fun w hw => matchT w (learn w hw).1 (learn w hw).2⟩⟩)
  exact ⟨s, lt_of_le_of_ne (reach_le q base hs) ne, learn, step.resolve_left ne,
    fun e => hy (mem_image.mpr ⟨(a,s), path, e⟩)⟩

end NPOracle.H2Closure.Exposure
