import Theoretical.Reverse.BlockConflictModel
import Theoretical.Machines.Core.Blocks
import Mathlib.Data.Finset.Sort

namespace NPOracle

variable {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}

private def opening (b : Block n) : Nat := binaryValue (b false)

private theorem opening_lt_of_before {a b : Block n} (ha : LegalBlock G g H a)
    (h : BlocksBefore G a b) : opening a < opening b :=
  ha.1.trans h.1

theorem independent_blocks_iff_set (k : Nat) :
    IndependentBlocks G g H k ↔ ∃ s, BlockIndependentSet G g H s ∧ s.card = k := by
  classical
  constructor
  · rintro ⟨b, hlegal, hbefore⟩
    let s := Finset.univ.image b
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact hlegal i
    · intro v hv w hw hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      intro hconf
      rcases lt_or_gt_of_ne (show i ≠ j from fun he => hn (congrArg b he)) with hij | hij
      · exact hconf (Or.inl (hbefore i j hij))
      · exact hconf (Or.inr (hbefore j i hij))
    · unfold s
      rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
      intro i j hij
      by_contra hn
      rcases lt_or_gt_of_ne hn with hs | hs
      · exact (ne_of_lt (opening_lt_of_before (hlegal i) (hbefore i j hs))) (congrArg opening hij)
      · exact (ne_of_lt (opening_lt_of_before (hlegal j) (hbefore j i hs))) (congrArg opening hij.symm)
  · rintro ⟨s, ⟨hlegal, hind⟩, hcard⟩
    have hinj : Set.InjOn opening (s : Set (Block n)) := by
      intro a ha b hb he
      by_contra hne
      rcases not_not.mp (hind a ha b hb hne) with h | h
      · exact (ne_of_lt (opening_lt_of_before (hlegal a ha) h)) he
      · exact (ne_of_lt (opening_lt_of_before (hlegal b hb) h)) he.symm
    let starts := s.image opening
    have hcount : starts.card = k := (Finset.card_image_of_injOn hinj).trans hcard
    let ordered := starts.orderEmbOfFin hcount
    have hdecode (i : Fin k) : ∃ b ∈ s, opening b = ordered i :=
      Finset.mem_image.mp (starts.orderEmbOfFin_mem hcount i)
    let b (i : Fin k) := Classical.choose (hdecode i)
    have hb (i : Fin k) : b i ∈ s ∧ opening (b i) = ordered i :=
      Classical.choose_spec (hdecode i)
    refine ⟨b, fun i => hlegal _ (hb i).1, ?_⟩
    intro i j hij
    have hlt : opening (b i) < opening (b j) := by
      rw [(hb i).2, (hb j).2]
      exact ordered.strictMono hij
    have hne : b i ≠ b j := fun he => (ne_of_lt hlt) (congrArg opening he)
    rcases not_not.mp (hind _ (hb i).1 _ (hb j).1 hne) with h | h
    · exact h
    · exact (not_lt_of_ge (opening_lt_of_before (hlegal _ (hb j).1) h).le hlt).elim

/-- R1 for the unordered conflict graph of legal blocks, with the actual
system's certificate restriction and endpoint parity. -/
theorem rank_eq_twice_block_conflict_number (hH : Respects G H) {k : Nat} (hr : IsRank G g H k) :
    ∃ s, IsBlockConflictNumber G g H s ∧
      k = 2 * s + (if g (zeroTranscript n) = g (run H) then 0 else 1) := by
  obtain ⟨s, hmax, he⟩ := block_number_exact hH hr
  refine ⟨s, ⟨(independent_blocks_iff_set s).mp hmax.1, ?_⟩, he⟩
  intro selected hselected
  exact hmax.2 _ ((independent_blocks_iff_set _).mpr ⟨selected, hselected, rfl⟩)

end NPOracle
