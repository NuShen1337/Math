import Theoretical.Hierarchy.H2.H2SamplerFilter

namespace NPOracle.H2Lowness.ParityFilter.Probe.Sampler

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue LocalCert

variable {D : Probe}

/-- Ordinary response algorithms leave the challenge unchanged. -/
def ofResponder (R : D.Responder) : Sampler D where
  bits := R.bits
  draw m t a r := (r, R.reply m t a r)
  timed hm ht a r ha hr := ⟨hr, R.timed hm ht a r ha hr⟩

theorem responder_iff (R : D.Responder) (P : Polynomial Nat) (m t : Nat) :
    (ofResponder R).hits P m t ↔ R.hits P m t := by
  have same (a : Transcript (R.bits.eval m)) :
      outputs ((ofResponder R).run m t a) ((ofResponder R).tape m t a) =
        fun z => R.run m t a z = true := by
    funext z
    simp only [outputs, run, tape, ofResponder, Responder.run, exists_eq_right]
  unfold hits Responder.hits
  apply exists_congr
  intro a
  rw [same a]

/-- A lower bound on the number of distinct challenges with
valid proofs suffices, without any assumption about preimages. -/
theorem filter (D : Probe) (G : Sampler D.direct) (P : Polynomial Nat)
    (base : Nat → Nat) (n : Nat) (works : ∀ m, n ≤ m → G.hits P m (base m)) :
    ∃ pick, InSigmaTwo (language pick) ∧
      (∀ m, pick m (base m)) ∧ (∀ m t, pick m t → t = base m ∨ ¬ D.low m t) := by
  obtain ⟨cut, sound⟩ := sound_cut P D G
  let k := max cut n
  -- At short lengths the verifier uses the finite table alone.
  let initial (m t : Nat) := (m < k ∧ t = base m) ∨ (k ≤ m ∧ G.pick P m t)
  refine ⟨initial, ?_, ?_, ?_⟩
  · exact G.uniform_initial P base k
  · intro m
    rcases lt_or_ge m k with lt | ge
    · exact .inl ⟨lt, rfl⟩
    · exact .inr ⟨ge, G.keep P (works m ((le_max_right _ _).trans ge))⟩
  · rintro m t (⟨_, same⟩ | ⟨ge, pass⟩)
    · exact .inl same
    · exact .inr fun low => sound m ((le_max_left _ _).trans ge) t low pass

end NPOracle.H2Lowness.ParityFilter.Probe.Sampler

namespace NPOracle.H2Closure

open BitOracleCount TodaExistential.Timed H2Lowness H2Lowness.ParityFilter Polynomial

/-- For single-batch parity, it suffices to sample successful pairs
covering an inverse-polynomial share of distinct challenges. Only
the forward computation on the seed needs a polynomial clock. -/
theorem parity_sampler_filter (h : InBPPNPBatch parityLanguage) :
    ∃ (tags : Polynomial Nat) (full : Nat → Nat → Prop) (base : Nat → Nat) (D : Probe),
      (∀ m, base m < tags.eval m ∧ full m (base m) ∧ ∀ r, D.direct.accepts m (base m) r) ∧
      ∀ G : D.direct.Sampler, ∀ P : Polynomial Nat, ∀ n : Nat,
        (∀ m, n ≤ m → G.hits P m (base m)) →
        (∃ pick, InSigmaTwo (language pick) ∧ (∀ m t, pick m t → full m t) ∧
          (∀ m, pick m (base m)) ∧ ∀ L, InPH L → Uses tags pick L) ∧ H2Collapse := by
  obtain ⟨tags, full, base, D, high, low, _, keep, _, core⟩ := parity_sampling_window h
  refine ⟨tags, full, base, D.totalize, fun m => ⟨(keep m).1, (keep m).2,
    Probe.direct_total (D.totalize_complete (high m))⟩, ?_⟩
  intro G P n ok
  obtain ⟨pick, hs, all, safe⟩ := Probe.Sampler.filter D.totalize G P base n ok
  have valid (m t : Nat) (pass : pick m t) : full m t := by
    rcases safe m t pass with rfl | good
    · exact (keep m).2
    · by_contra nf
      exact good (D.totalize_low (low m t nf))
  have use (L) (hl : InPH L) : Uses tags pick L :=
    (core L hl).1 pick valid (fun m => ⟨⟨_, (keep m).1⟩, le_rfl, all m⟩)
  exact ⟨⟨pick, hs, valid, all, use⟩, h2_collapse_of_lower h fun L hl => discharge (use L hl) hs⟩

end NPOracle.H2Closure
