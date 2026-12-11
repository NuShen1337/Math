import Theoretical.Hierarchy.H2.H2SampledAssignment

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

namespace Family

variable {A : PolynomialSATBatchDecision} {n : Nat}

open H2Closure
open H2Closure.FirstAssignment (code cap bounds code_timed)

variable {Z : Type} {s : Z → List Bool} {m : Z → Nat} {L : List Bool → Prop}
variable (D : DeterministicAdvice.Bounded L)

private def request {w : Nat} (q : BoundedWord w) (r : Transcript w) (i : Fin w) :
    BoundedWord (cap w) := ⟨code q r i, (bounds q r i).2⟩

def recover {w : Nat} (a : Transcript (D.size (cap w))) (q : BoundedWord w) (r : Transcript w) :
    Transcript w := fun i => D.run a (request q r i)

private theorem clock (hm : Counts s m) : Counts s (fun z => cap (m z)) :=
  ((Counts.constant _ 5).mul hm).add (Counts.constant _ 2)

theorem recover_timed (hm : Counts s m) (a : ∀ z, Transcript (D.size (cap (m z))))
    (ha : Writes s (fun z => List.ofFn (a z)))
    (q : ∀ z, BoundedWord (m z)) (hq : Writes s (fun z => (q z).val))
    (r : ∀ z, Transcript (m z)) (hr : Writes s (fun z => List.ofFn (r z))) :
    Writes s (fun z => List.ofFn (recover D (a z) (q z) (r z))) := by
  apply Writes.digits hm
  have data := code_timed (fun z : Rows m => q z.1) (fun z => r z.1) (fun z => z.2)
    (hq.row m) (hr.row m) (Counts.column s m)
  exact D.timed ((clock hm).row m) (fun z => a z.1)
    (fun z => request (q z.1) (r z.1) z.2) (ha.row m) data

private def truncate (w : Nat) (q : List Bool) : BoundedWord w :=
  ⟨q.take w, by simp⟩

def solver (A : PolynomialSATBatchDecision) : Family A where
  bits n := D.size (cap (width A (limit n)))
  length hn := D.clock (clock (width_writer A (limit_writer hn)))
  generate _ a k q u := recover D a (truncate _ q) (preference A k q u)
  timed hn x hx r hr i hi k hk a ha := by
    have hq := occurrence_writer A hn x hx r hr i hi k hk
    have hw := width_writer A (limit_writer hn)
    have hp := preference_writer A hn k hk _ hq _ (tape_writer A hn x hx r hr i hi k hk)
    exact recover_timed D hw a ha (fun z => truncate _ (occurrence A _ (x z)
      ((Decode.row A _ (r z)).1 (i z)) (k z))) (hq.take hw) _ hp

/-- One fixed key works simultaneously for all queries and all preferred
assignments of the given width. -/
theorem recover_all
    (spec : ∀ w (q : BoundedWord w) (r : Transcript w) (i : Fin w),
      L (code q r i) ↔ FirstAssignment.bit q.val r i) (w : Nat) :
    ∃ a : Transcript (D.size (cap w)), ∀ (q : BoundedWord w) (r : Transcript w),
      (∃ y, (paddedCircuit w q.val).eval y = true) →
      (paddedCircuit w q.val).eval (recover D a q r) = true ∧
        ((paddedCircuit w q.val).eval r = true → recover D a q r = r) := by
  obtain ⟨a, ha⟩ := D.correct (cap w)
  refine ⟨a, fun q r sat => ?_⟩
  have answer (i) : recover D a q r i = true ↔ FirstAssignment.bit q.val r i := by
    rw [recover, ha]
    exact (@decide_eq_true_iff (L (code q r i)) (Classical.propDecidable _)).trans (spec w q r i)
  obtain ⟨x, hx, bits⟩ := FirstAssignment.coherent q.val r sat
  have eq : recover D a q r = x :=
    funext fun i => Bool.eq_iff_iff.mpr ((answer i).trans (bits i))
  refine ⟨eq.symm ▸ hx, fun hr => funext fun i => ?_⟩
  exact Bool.eq_iff_iff.mpr ((answer i).trans (FirstAssignment.prefer _ _ hr _))

def Exact (G : Family A) := ∀ n, ∃ a : G.Key n,
  ∀ (x : Transcript n) (u : Sample A n) (k : Fin (positions A n)),
    let Q := paddedCircuit (width A (limit n)) (occurrence A n x u k)
    (∃ y, Q.eval y = true) → Q.eval (G.propose x u k a) = true

theorem solver_exact
    (spec : ∀ w (q : BoundedWord w) (r : Transcript w) (i : Fin w),
      L (code q r i) ↔ FirstAssignment.bit q.val r i) (A : PolynomialSATBatchDecision) :
    (solver D A).Exact := by
  intro n
  obtain ⟨a, ok⟩ := recover_all D spec (width A (limit n))
  refine ⟨a, fun x u k sat => ?_⟩
  let q := occurrence A n x u k
  let w := width A (limit n)
  let r := preference A k q (view A x u k)
  have eq : (truncate w q).val = q := List.take_of_length_le (size A n x u k)
  have yes := ok (truncate w q) r
  rw [eq] at yes
  exact (yes sat).1

theorem Exact.rate {G : Family A} (h : G.Exact) (n : Nat) : G.rate n 1 := by
  intro k _ bank _
  obtain ⟨a, ok⟩ := h n
  refine ⟨a, ?_⟩
  rw [one_mul]
  exact eventCount_mono fun z hz => ⟨hz, ok (fun _ => true) z.1 z.2 hz.1⟩

theorem exact_of_advice (h : DeterministicAdvice BitOracleCount.parityLanguage)
    (A : PolynomialSATBatchDecision) : ∃ G : Family A, G.Exact := by
  obtain ⟨L, hL, spec⟩ := FirstAssignment.language
  obtain ⟨D⟩ := (h.ph (sigma_two_ph hL)).bounded
  exact ⟨solver D A, solver_exact D spec A⟩

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open Polynomial BitOracleTime RawSATBatch TodaExistential.Timed BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

/-- For any accurate batch machine, the proposed inverse-polynomial
residual bound is equivalent to deterministic advice for parity. -/
theorem dynamic_rate_iff (A : PolynomialSATBatchDecision) (acc : Accurate A) :
    (∃ (G : Family A) (P : Polynomial Nat), ∀ n, G.rate n (P.eval n)) ↔
      DeterministicAdvice parityLanguage := by
  constructor
  · rintro ⟨G, P, progress⟩
    exact (dynamic_rate_consequences G acc P progress).2
  · intro h
    obtain ⟨G, ok⟩ := Family.exact_of_advice h A
    exact ⟨G, 1, fun n => by rw [eval_one]; exact ok.rate n⟩

end NPOracle.H2Closure
