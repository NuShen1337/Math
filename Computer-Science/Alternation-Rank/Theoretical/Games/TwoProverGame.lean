import Theoretical.Witness.WitnessProbability
import Theoretical.Games.GameModel
import Theoretical.Machines.Core.FiniteMaximum
import Theoretical.Reverse.Metric

open scoped BigOperators

namespace NPOracle

namespace TwoProverGame

variable {Tape Q₁ Q₂ A₁ A₂ : Type}

private theorem count_le [Fintype Tape] (game : TwoProverGame Tape Q₁ Q₂ A₁ A₂)
    (s : Strategies Q₁ Q₂ A₁ A₂) :
    game.acceptedCount s ≤ Fintype.card Tape := by
  classical
  unfold acceptedCount eventCount
  exact @Finset.card_filter_le _ Finset.univ _
    (fun _ => Classical.propDecidable _)

theorem optimalCount_exists [Fintype Tape] [Nonempty A₁] [Nonempty A₂]
    (game : TwoProverGame Tape Q₁ Q₂ A₁ A₂) : ∃ v, game.OptimalCount v := by
  let s : Strategies Q₁ Q₂ A₁ A₂ :=
    (fun _ => Classical.choice ‹Nonempty A₁›, fun _ => Classical.choice ‹Nonempty A₂›)
  let P (v : Nat) := ∃ t, game.acceptedCount t = v
  obtain ⟨k, h, _, hup⟩ := largestBelow P (Fintype.card Tape)
    (game.acceptedCount s) (count_le game s) ⟨s, rfl⟩
  exact ⟨k, h, fun t => hup _ ⟨t, rfl⟩ (count_le game t)⟩

private theorem coherent_all_order {N m : Nat} (game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂)
    {r : Fin m → Record (Fin N) A₁ A₂}
    (h : ∀ i j, i < j → game.ReplyConsistent (r i) (r j)) :
    ∀ i j, game.ReplyConsistent (r i) (r j) := by
  intro i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact h i j hij
  · subst j
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun he => ((h j i hij).1 he.symm).symm, fun he => ((h j i hij).2 he.symm).symm⟩

private noncomputable def agreeOnRecords {I Q A : Type} [Nonempty A]
    (key : I → Q) (response : I → A) (q : Q) : A := by
  classical
  exact if h : ∃ i, key i = q then response (Classical.choose h) else Classical.choice ‹Nonempty A›

private theorem agreeOnRecords_key {I Q A : Type} [Nonempty A]
    (key : I → Q) (response : I → A)
    (h : ∀ i j, key i = key j → response i = response j) (i : I) :
    agreeOnRecords key response (key i) = response i := by
  have he : ∃ j, key j = key i := ⟨i, rfl⟩
  rw [agreeOnRecords, dite_eq_left he]
  exact h (Classical.choose he) i (Classical.choose_spec he)

/-- Every pairwise compatible family of accepting records extends to one
deterministic strategy pair, which accepts all of its distinct random tapes. -/
theorem compatible_records_le {N m : Nat} [Nonempty A₁] [Nonempty A₂]
    (game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂) (h : game.CompatibleRecords m) :
    ∃ s, m ≤ game.acceptedCount s := by
  classical
  obtain ⟨r, ha, hr⟩ := h
  have hpair := coherent_all_order game (fun i j hij => (hr i j hij).2)
  let s₁ := agreeOnRecords (fun i => game.question₁ (r i).tape) (fun i => (r i).reply₁)
  let s₂ := agreeOnRecords (fun i => game.question₂ (r i).tape) (fun i => (r i).reply₂)
  have h₁ (i) : s₁ (game.question₁ (r i).tape) = (r i).reply₁ :=
    agreeOnRecords_key _ _ (fun i j => (hpair i j).1) i
  have h₂ (i) : s₂ (game.question₂ (r i).tape) = (r i).reply₂ :=
    agreeOnRecords_key _ _ (fun i j => (hpair i j).2) i
  let Acc := {t : Fin N // game.accept t (s₁ (game.question₁ t)) (s₂ (game.question₂ t)) = true}
  let f (i : Fin m) : Acc := ⟨(r i).tape, by
    rw [h₁, h₂]
    exact ha i⟩
  have hinj : Function.Injective f := by
    intro i j he
    have he' := congrArg Subtype.val he
    change (r i).tape = (r j).tape at he'
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (ne_of_lt (hr i j hlt).1 he').elim
    · exact he
    · exact (ne_of_lt (hr j i hgt).1 he'.symm).elim
  refine ⟨(s₁, s₂), ?_⟩
  unfold acceptedCount
  rw [eventCount_card]
  have hcard := Nat.card_le_card_of_injective f hinj
  simpa only [Nat.card_fin] using hcard

private theorem length_accept_filter {N : Nat} (f : Fin N → Bool) :
    ((List.finRange N).filter f).length = eventCount (Fin N) (fun t => f t = true) := by
  classical
  have h : (List.finRange N).toFinset = (Finset.univ : Finset (Fin N)) := by
    ext i
    simp
  unfold eventCount
  rw [← h, ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter f)]
  congr 1
  ext i
  simp

/-- Conversely an accepting strategy supplies a compatible chronological record
for each tape on which it wins. -/
theorem accepted_count_records {N : Nat} (game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂)
    (s : Strategies Q₁ Q₂ A₁ A₂) : game.CompatibleRecords (game.acceptedCount s) := by
  let f t := game.accept t (s.1 (game.question₁ t)) (s.2 (game.question₂ t))
  let ts := (List.finRange N).filter f
  have hlen : ts.length = game.acceptedCount s := length_accept_filter f
  let tape (i : Fin (game.acceptedCount s)) := ts[Fin.cast hlen.symm i]
  let r (i : Fin (game.acceptedCount s)) : Record (Fin N) A₁ A₂ :=
    ⟨tape i, s.1 (game.question₁ (tape i)), s.2 (game.question₂ (tape i))⟩
  have hs : ts.Pairwise (· < ·) := (List.pairwise_lt_finRange N).filter f
  refine ⟨r, ?_, ?_⟩
  · intro i
    have hm : tape i ∈ ts := List.getElem_mem ..
    exact (List.mem_filter.mp hm).2
  · intro i j hij
    refine ⟨hs.rel_getElem_of_lt (i := i.val) (j := j.val)
      (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) hij, ?_⟩
    exact ⟨fun he => congrArg s.1 he, fun he => congrArg s.2 he⟩

theorem optimal_records {N k : Nat} [Nonempty A₁] [Nonempty A₂]
    (game : TwoProverGame (Fin N) Q₁ Q₂ A₁ A₂) (h : game.OptimalCount k) :
    game.CompatibleRecords k ∧ ∀ l, game.CompatibleRecords l → l ≤ k := by
  obtain ⟨s, hs⟩ := h.1
  refine ⟨hs ▸ accepted_count_records game s, fun l hl => ?_⟩
  obtain ⟨t, ht⟩ := compatible_records_le game hl
  exact Nat.le_trans ht (h.2 t)

theorem dualRail_no_drop_iff {a : Nat} (x y : Transcript a) :
    (∀ j, dualRail x j = true → dualRail y j = true) ↔ x = y := by
  constructor
  · intro h
    funext i
    cases hx : x i <;> cases hy : y i
    · rfl
    · have hc := h (i, true) (by simp [dualRail, hx])
      simp [dualRail, hy] at hc
    · have hc := h (i, false) (by simp [dualRail, hx])
      simp [dualRail, hy] at hc
    · rfl
  · intro he j hj
    simpa [he] using hj

private theorem acceptedCount_sum [Fintype Tape] (game : TwoProverGame Tape Q₁ Q₂ A₁ A₂)
    (s : Strategies Q₁ Q₂ A₁ A₂) :
    game.acceptedCount s =
      ∑ t, if game.accept t (s.1 (game.question₁ t)) (s.2 (game.question₂ t)) then 1 else 0 := by
  classical
  unfold acceptedCount eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : game.accept t (s.1 (game.question₁ t)) (s.2 (game.question₂ t)) = true <;>
    simp [ht]

theorem public_mix_count {I : Type} [Fintype Tape] [Fintype I]
    (games : I → TwoProverGame Tape Q₁ Q₂ A₁ A₂)
    (values : I → Nat) (h : ∀ i, (games i).OptimalCount (values i)) :
    (publicMix games).OptimalCount (∑ i, values i) := by
  classical
  have factor (s : Strategies (I × Q₁) (I × Q₂) A₁ A₂) :
      (publicMix games).acceptedCount s =
        ∑ i, (games i).acceptedCount (fun q => s.1 (i, q), fun q => s.2 (i, q)) := by
    simp only [acceptedCount_sum, publicMix, Fintype.sum_prod_type]
  let best (i : I) := Classical.choose (h i).1
  have hb (i : I) := Classical.choose_spec (h i).1
  let s : Strategies (I × Q₁) (I × Q₂) A₁ A₂ := (fun q => (best q.1).1 q.2,
    fun q => (best q.1).2 q.2)
  refine ⟨⟨s, ?_⟩, fun s' => ?_⟩
  · rw [factor]
    exact Finset.sum_congr rfl fun i _ => hb i
  · rw [factor]
    exact Finset.sum_le_sum fun i _ => (h i).2 _

end TwoProverGame

end NPOracle
