import Theoretical.Witness.FinalOutputModel
import Theoretical.Machines.Core.Blocks
import Paper.CompleteNegative

namespace NPOracle

namespace FinalOutput

variable {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool}

@[simp] theorem prefix_append (x : Transcript n) (b : Bool) : priorBits (append x b) = x :=
  Fin.init_snoc (α := fun _ => Bool) b x

@[simp] theorem out_append (x : Transcript n) (b : Bool) : out (append x b) = b :=
  Fin.snoc_last (α := fun _ => Bool) b x

private theorem last_history (x : Transcript (n + 1)) : history x (Fin.last n) = priorBits x := rfl

private theorem prior_local (x y : Transcript (n + 1)) (i : Fin n) :
    LocalLE (graph G) i.castSucc (history x i.castSucc) (history y i.castSucc) ↔
      LocalLE G i (history (priorBits x) i) (history (priorBits y) i) := by
  unfold LocalLE graph history priorBits Fin.init
  simp only [Fin.lastCases_castSucc]
  rfl

private theorem last_local {p q : History (Fin.last n)} :
    LocalLE (graph G) (Fin.last n) p q ↔ p = q := by
  constructor
  · intro h
    funext j
    exact Bool.eq_iff_iff.mpr ⟨(h j).1 (by simp [graph]), (h j).2 (by simp [graph])⟩
  · rintro rfl
    exact localLE_refl _ _

theorem appended_graph_compatible (x y : Transcript (n + 1)) :
    Compatible (graph G) x y ↔ Compatible G (priorBits x) (priorBits y) ∧
      (out x = true → priorBits x = priorBits y → out y = true) := by
  constructor
  · intro h
    exact ⟨fun j hj hl => h j.castSucc hj ((prior_local x y j).mpr hl),
      fun hx hxy => h (Fin.last n) hx (last_local.mpr hxy)⟩
  · rintro ⟨hc, hl⟩ i
    induction i using Fin.lastCases with
    | last => exact fun hx hp => hl hx (last_local.mp hp)
    | cast j => exact fun hx hp => hc j hx ((prior_local x y j).mp hp)

theorem actual_respects : Respects (graph G) (actual g) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    intro p q h
    have he := last_local.mp h
    subst q
    exact id
  | cast i =>
    intro p q _ h
    simp [actual]

theorem appended_certified (x : Transcript (n + 1)) :
    Certified (actual g) x ↔ (out x = true → g (priorBits x) = true) := by
  constructor
  · intro hc ho
    have h := hc (Fin.last n) (Nat.lt_succ_self _) ho
    simpa [actual, last_history] using h
  · intro h i _
    induction i using Fin.lastCases with
    | last => simpa [actual, out, last_history] using h
    | cast i => simp [actual]

theorem appended_output (g : Transcript n → Bool) : out (run (actual g)) = g (ones n) := by
  have hrun : Runs (actual g) (append (ones n) (g (ones n))) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      unfold actual
      simp only [Fin.lastCases_last]
      change (out (append (ones n) (g (ones n))) = true) ↔
        (g (history (append (ones n) (g (ones n))) (Fin.last n)) = true)
      rw [out_append, last_history, prefix_append]
    | cast i => simp [actual, append, ones]
  rw [runs_unique (run_spec _) hrun, out_append]

theorem append_blocks {k : Nat} (h₀ : g (zeroTranscript n) = false)
    (h : IndependentBlocks G g (topSystem n) k) :
    IndependentBlocks (graph G) out (actual g) k := by
  obtain ⟨b, hb, horder⟩ := h
  let lifted (i : Fin k) (p : Bool) := append (b i p) (!p)
  have compact (i : Fin k) (p : Bool) : priorBits (lifted i p) = b i p := prefix_append _ _
  have displayed (i : Fin k) (p : Bool) : out (lifted i p) = !p := out_append _ _
  have lifts (i j : Fin k) (p q : Bool) (hco : Compatible G (b i p) (b j q))
      (hstrict : binaryValue (b i p) < binaryValue (b j q)) :
      Compatible (graph G) (lifted i p) (lifted j q) := by
    apply (appended_graph_compatible _ _).mpr
    rw [compact, compact]
    exact ⟨hco, fun _ h => (Nat.ne_of_lt hstrict (congrArg binaryValue h)).elim⟩
  have diff (i j : Fin k) (p q : Bool) (hstrict : binaryValue (b i p) < binaryValue (b j q)) :
      lifted i p ≠ lifted j q := by
    intro h
    have he := congrArg priorBits h
    rw [compact, compact] at he
    exact Nat.ne_of_lt hstrict (congrArg binaryValue he)
  refine ⟨lifted, ?_, ?_⟩
  · intro i
    have hstrict := (hb i).1
    have hc := lifts i i false true (hb i).2.1 hstrict
    refine ⟨compatible_binary_lt hc (diff i i _ _ hstrict), hc, ?_, ?_, ?_⟩
    · rw [displayed]; change true ≠ false; decide
    · exact displayed i true
    · intro p
      apply (appended_certified _).mpr
      rw [compact, displayed]
      cases p
      · intro _
        have hn := (hb i).2.2.1
        rw [h₀] at hn
        cases hr : g (b i false)
        · exact (hn hr).elim
        · rfl
      · intro he
        cases he
  · intro i j hij
    have hbefore := horder i j hij
    have hbvalue (i : Fin k) (p : Bool) :
        binaryValue (b i false) ≤ binaryValue (b i p) ∧
        binaryValue (b i p) ≤ binaryValue (b i true) := by
      cases p <;> exact ⟨by first | rfl | exact (hb i).1.le,
        by first | rfl | exact (hb i).1.le⟩
    have hstrict (p q : Bool) : binaryValue (b i p) < binaryValue (b j q) :=
      ((hbvalue i p).2.trans_lt hbefore.1).trans_le (hbvalue j q).1
    have hpair (p q : Bool) := lifts i j p q (hbefore.2 p q) (hstrict p q)
    exact ⟨compatible_binary_lt (hpair true false) (diff i j _ _ (hstrict true false)), hpair⟩

/-- Positive openings in the actual wrapped system have distinct prefixes.
The intervening zero forces the priorBits to change before a later opening. -/
theorem opening_prefixes {k : Nat} {b : Fin k → Block (n + 1)}
    (hb : ∀ i, LegalBlock (graph G) out (actual g) (b i))
    (horder : ∀ i j, i < j → BlocksBefore (graph G) (b i) (b j)) :
    (∀ i, g (priorBits (b i false)) = true) ∧
      (∀ i j, i < j → Compatible G (priorBits (b i false)) (priorBits (b j false)) ∧
        priorBits (b i false) ≠ priorBits (b j false)) := by
  have positive (i : Fin k) : out (b i false) = true := by
    have hn := (hb i).2.2.1
    cases he : out (b i false)
    · exact (hn he).elim
    · rfl
  refine ⟨fun i => (appended_certified _).mp ((hb i).2.2.2.2 false) (positive i), ?_⟩
  intro i j hij
  have hco := (horder i j hij).2
  have hmid := (appended_graph_compatible _ _).mp (hb i).2.1
  have hnext := (appended_graph_compatible _ _).mp (hco true false)
  refine ⟨((appended_graph_compatible _ _).mp (hco false false)).1, ?_⟩
  intro he
  have mid_eq : priorBits (b i false) = priorBits (b i true) := by
    by_contra hne
    have hlt := compatible_binary_lt hmid.1 hne
    rw [he] at hlt
    exact Nat.not_lt_of_ge (by
      by_cases he' : priorBits (b i true) = priorBits (b j false)
      · simp [he']
      · exact (compatible_binary_lt hnext.1 he').le) hlt
  exact Bool.noConfusion (((hb i).2.2.2.1).symm.trans (hmid.2 (positive i) mid_eq))

end FinalOutput

end NPOracle
