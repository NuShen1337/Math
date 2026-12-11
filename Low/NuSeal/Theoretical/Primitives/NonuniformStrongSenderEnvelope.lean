import Theoretical.Transfer.NonuniformSecurityEnvelope

/-!
# A uniform sender envelope with one effective slot for each fixed key

This is the quantifier conversion in the main source document, section 1.3,
and the second-stage specification, section 2.4. `K n` ranges over all keys
admitted by one fixed polynomial resource envelope, including malformed and
nonuniformly named keys. `C n` contains the full pair of payloads, test, and
classical context. `allowed n key bit ctx` includes both the resource bound
and equality of the two payloads in the selected slot `bit`. The actual
acceptance-probability difference `gap n key ctx` does not depend on which
slot is declared effective.

The accepted strong sender premise chooses a single slot sequence after the
key sequence and before every context sequence. A diagonal argument preserves
that order and produces uniform inverse-polynomial decay. Suprema of bounded
real gaps then give the max-key/min-slot/max-context envelope, without assuming
finite types or attained maxima. The resulting selector is a mathematical
function of the key and security index; no efficient selector is asserted.

This is a consequence of the supplied strong nonuniform security premise,
not a new primitive-security assumption or a conversion to statistical security.
The concrete instantiation must discharge all resource/admissibility conditions
and supply a harmless admitted context at every key and slot.
-/

noncomputable section
namespace NuSeal.NonuniformStrongSenderEnvelope

variable {K C : Nat → Type*}
  (allowed : ∀ n, K n → Bool → C n → Prop)
  (gap : ∀ n, K n → C n → ℝ)

/-- One slot family is fixed before all payload/test/context families. -/
def StrongNonuniformSecurity : Prop :=
  ∀ keys : (∀ n, K n), ∃ slots : Nat → Bool,
    ∀ contexts : (∀ n, C n),
      (∀ n, allowed n (keys n) (slots n) (contexts n)) →
        Negligible (fun n => gap n (keys n) (contexts n))

/-- For each fixed key there is one slot that works for every admitted
context. The cutoff is uniform over both keys and contexts. -/
def UniformStrongDecay : Prop :=
  ∀ exponent : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ key : K n,
    ∃ bit : Bool, ∀ ctx : C n, allowed n key bit ctx →
      |gap n key ctx| ≤ 1 / ((n : ℝ) + 1) ^ exponent

/-- Bad indices first choose a key for which both slots fail. After strong
security fixes its one slot sequence, a single nonuniform context sequence
witnesses failure for those selected slots. The filler contexts make this
sequence admissible at every other index as well. -/
theorem uniformStrongDecay_of_nonuniform
    (baseKey : ∀ n, K n)
    (baseContext : ∀ n, K n → Bool → C n)
    (hbase : ∀ n key bit, allowed n key bit (baseContext n key bit))
    (hsecurity : StrongNonuniformSecurity allowed gap) :
    UniformStrongDecay allowed gap := by
  classical
  intro exponent
  by_contra h
  push Not at h
  let bad (n : Nat) (key : K n) : Prop :=
    ∀ bit : Bool, ∃ ctx : C n,
      allowed n key bit ctx ∧ 1 / ((n : ℝ) + 1) ^ exponent < |gap n key ctx|
  let keys (n : Nat) : K n :=
    if hk : ∃ key, bad n key then Classical.choose hk else baseKey n
  have hbadKeys : ∀ n, (∃ key, bad n key) → bad n (keys n) := by
    intro n hn
    dsimp only [keys]
    rw [dite_eq_left hn]
    exact Classical.choose_spec hn
  obtain ⟨slots, hslots⟩ := hsecurity keys
  let contexts (n : Nat) : C n :=
    if hc : ∃ ctx, allowed n (keys n) (slots n) ctx ∧
        1 / ((n : ℝ) + 1) ^ exponent < |gap n (keys n) ctx|
      then Classical.choose hc else baseContext n (keys n) (slots n)
  have hadmissible : ∀ n, allowed n (keys n) (slots n) (contexts n) := by
    intro n
    dsimp only [contexts]
    split_ifs with hc
    · exact (Classical.choose_spec hc).1
    · exact hbase n (keys n) (slots n)
  obtain ⟨N, hN⟩ := hslots contexts hadmissible exponent
  obtain ⟨n, hn, key, hkey⟩ := h N
  have hctx := hbadKeys n ⟨key, hkey⟩ (slots n)
  have hfailure : 1 / ((n : ℝ) + 1) ^ exponent < |gap n (keys n) (contexts n)| := by
    dsimp only [contexts]
    rw [dite_eq_left hctx]
    exact (Classical.choose_spec hctx).2
  exact (not_lt_of_ge (hN n hn)) hfailure

/-- Zero makes the supremum well defined even if there are no contexts
admitted at a particular key and slot. -/
def scoreValues (n : Nat) (key : K n) (bit : Bool) : Set ℝ :=
  {x | x = 0 ∨ ∃ ctx, allowed n key bit ctx ∧ x = |gap n key ctx|}

def score (n : Nat) (key : K n) (bit : Bool) : ℝ :=
  sSup (scoreValues allowed gap n key bit)

theorem scoreValues_nonempty (n : Nat) (key : K n) (bit : Bool) :
    (scoreValues allowed gap n key bit).Nonempty := ⟨0, Or.inl rfl⟩

theorem scoreValues_bddAbove
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) (key : K n) (bit : Bool) :
    BddAbove (scoreValues allowed gap n key bit) := by
  refine ⟨1, ?_⟩
  intro x hx
  rcases hx with rfl | ⟨ctx, hctx, rfl⟩
  · norm_num
  · exact hbounded n key bit ctx hctx

theorem score_nonneg
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) (key : K n) (bit : Bool) :
    0 ≤ score allowed gap n key bit :=
  le_csSup (scoreValues_bddAbove allowed gap hbounded n key bit) (Or.inl rfl)

theorem le_score
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) (key : K n) (bit : Bool) (ctx : C n)
    (hctx : allowed n key bit ctx) :
    |gap n key ctx| ≤ score allowed gap n key bit :=
  le_csSup (scoreValues_bddAbove allowed gap hbounded n key bit)
    (Or.inr ⟨ctx, hctx, rfl⟩)

theorem score_le (n : Nat) (key : K n) (bit : Bool) (bound : ℝ)
    (hbound : 0 ≤ bound)
    (hcontexts : ∀ ctx, allowed n key bit ctx → |gap n key ctx| ≤ bound) :
    score allowed gap n key bit ≤ bound := by
  apply csSup_le (scoreValues_nonempty allowed gap n key bit)
  intro x hx
  rcases hx with rfl | ⟨ctx, hctx, rfl⟩
  · exact hbound
  · exact hcontexts ctx hctx

theorem score_le_one
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) (key : K n) (bit : Bool) :
    score allowed gap n key bit ≤ 1 :=
  score_le allowed gap n key bit 1 (by norm_num) (hbounded n key bit)

def minScore (n : Nat) (key : K n) : ℝ :=
  min (score allowed gap n key false) (score allowed gap n key true)

/-- This choice is independent of the context queried later. It is not
claimed to be computable or supplied to a reduction. -/
def bestChoice (n : Nat) (key : K n) : Bool :=
  if score allowed gap n key false ≤ score allowed gap n key true then false else true

theorem score_bestChoice_eq_minScore (n : Nat) (key : K n) :
    score allowed gap n key (bestChoice allowed gap n key) = minScore allowed gap n key := by
  unfold bestChoice minScore
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_lt (lt_of_not_ge h))).symm

theorem minScore_le_score (n : Nat) (key : K n) (bit : Bool) :
    minScore allowed gap n key ≤ score allowed gap n key bit := by
  cases bit
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem minScore_nonneg
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) (key : K n) : 0 ≤ minScore allowed gap n key :=
  le_min (score_nonneg allowed gap hbounded n key false)
    (score_nonneg allowed gap hbounded n key true)

theorem minScore_le_one
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) (key : K n) : minScore allowed gap n key ≤ 1 :=
  le_trans (minScore_le_score allowed gap n key false)
    (score_le_one allowed gap hbounded n key false)

def envelopeValues (n : Nat) : Set ℝ :=
  {x | x = 0 ∨ ∃ key : K n, x = minScore allowed gap n key}

/-- The supremum over keys of the better slot's worst admitted gap, with
zero added to handle an empty key type without a partial supremum. -/
def envelope (n : Nat) : ℝ := sSup (envelopeValues allowed gap n)

theorem envelopeValues_nonempty (n : Nat) :
    (envelopeValues allowed gap n).Nonempty := ⟨0, Or.inl rfl⟩

theorem envelopeValues_bddAbove
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) : BddAbove (envelopeValues allowed gap n) := by
  refine ⟨1, ?_⟩
  intro x hx
  rcases hx with rfl | ⟨key, rfl⟩
  · norm_num
  · exact minScore_le_one allowed gap hbounded n key

theorem envelope_nonneg
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) : 0 ≤ envelope allowed gap n :=
  le_csSup (envelopeValues_bddAbove allowed gap hbounded n) (Or.inl rfl)

theorem minScore_le_envelope
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) (key : K n) : minScore allowed gap n key ≤ envelope allowed gap n :=
  le_csSup (envelopeValues_bddAbove allowed gap hbounded n) (Or.inr ⟨key, rfl⟩)

theorem envelope_le_one
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) : envelope allowed gap n ≤ 1 := by
  apply csSup_le (envelopeValues_nonempty allowed gap n)
  intro x hx
  rcases hx with rfl | ⟨key, rfl⟩
  · norm_num
  · exact minScore_le_one allowed gap hbounded n key

/-- The same slot handles every allowed payload pair, test, and context. -/
theorem gap_le_envelope
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (n : Nat) (key : K n) (ctx : C n)
    (hctx : allowed n key (bestChoice allowed gap n key) ctx) :
    |gap n key ctx| ≤ envelope allowed gap n := by
  apply le_trans (le_score allowed gap hbounded n key (bestChoice allowed gap n key) ctx hctx)
  rw [score_bestChoice_eq_minScore]
  exact minScore_le_envelope allowed gap hbounded n key

/-- Uniform decay of the strong min-slot guarantee suffices for negligibility
of one envelope over all keys. No supremum needs to be attained. -/
theorem envelope_negligible
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (hdecay : UniformStrongDecay allowed gap) : Negligible (envelope allowed gap) := by
  intro exponent
  obtain ⟨N, hN⟩ := hdecay exponent
  refine ⟨N, fun n hn => ?_⟩
  rw [abs_of_nonneg (envelope_nonneg allowed gap hbounded n)]
  apply csSup_le (envelopeValues_nonempty allowed gap n)
  intro x hx
  rcases hx with rfl | ⟨key, rfl⟩
  · positivity
  · obtain ⟨bit, hbit⟩ := hN n hn key
    exact le_trans (minScore_le_score allowed gap n key bit)
      (score_le allowed gap n key bit _ (by positivity) hbit)

/-- Fixed-envelope strong sender security, with an explicit single selector
before all context quantifiers. The selector can depend on this fixed envelope
and the key but never on the later payload/test/context choice. -/
theorem exists_negligible_uniform_selector_envelope
    (baseKey : ∀ n, K n)
    (baseContext : ∀ n, K n → Bool → C n)
    (hbase : ∀ n key bit, allowed n key bit (baseContext n key bit))
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (hsecurity : StrongNonuniformSecurity allowed gap) :
    ∃ rho : Nat → ℝ, ∃ selector : (∀ n, K n → Bool),
      Negligible rho ∧ (∀ n, 0 ≤ rho n) ∧
        ∀ n key ctx, allowed n key (selector n key) ctx → |gap n key ctx| ≤ rho n :=
  ⟨envelope allowed gap, bestChoice allowed gap,
    envelope_negligible allowed gap hbounded
      (uniformStrongDecay_of_nonuniform allowed gap baseKey baseContext hbase hsecurity),
    envelope_nonneg allowed gap hbounded, gap_le_envelope allowed gap hbounded⟩

/-- The source specification's quantifier order: one negligible bound,
then every key, then one effective slot, then all admitted contexts. -/
theorem exists_negligible_uniform_envelope
    (baseKey : ∀ n, K n)
    (baseContext : ∀ n, K n → Bool → C n)
    (hbase : ∀ n key bit, allowed n key bit (baseContext n key bit))
    (hbounded : ∀ n key bit ctx, allowed n key bit ctx → |gap n key ctx| ≤ 1)
    (hsecurity : StrongNonuniformSecurity allowed gap) :
    ∃ rho : Nat → ℝ, Negligible rho ∧ (∀ n, 0 ≤ rho n) ∧
      ∀ n key, ∃ bit : Bool, ∀ ctx,
        allowed n key bit ctx → |gap n key ctx| ≤ rho n := by
  obtain ⟨rho, selector, hnegligible, hnonneg, hbound⟩ :=
    exists_negligible_uniform_selector_envelope allowed gap baseKey baseContext hbase hbounded hsecurity
  exact ⟨rho, hnegligible, hnonneg, fun n key => ⟨selector n key, hbound n key⟩⟩

end NuSeal.NonuniformStrongSenderEnvelope
