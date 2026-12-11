import Theoretical.Hierarchy.Advice.UniformTwoPadded
import Theoretical.Hierarchy.Advice.FixedCheckerTapes
import Theoretical.Hierarchy.Advice.UniformParityChallengeTime

namespace NPOracle.H2Lowness.ParityFilter

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue
open AdaptiveSATBlocks (readPair)
open scoped BigOperators

/-- One integer encodes the parity length bound and the threshold. -/
def code (m t : Nat) := (m + t) * (m + t) + m

def root (n : Nat) :=
  ∑ i : Fin n, if (i.val + 1) * (i.val + 1) ≤ n then 1 else 0

def left (n : Nat) := n - root n * root n
def right (n : Nat) := root n - left n

private theorem root_code (m t : Nat) : root (code m t) = m + t := by
  let k := m + t
  have le : k ≤ code m t := by unfold code k; nlinarith
  have iff (i : Nat) : (i + 1) * (i + 1) ≤ code m t ↔ i < k := by
    unfold code k
    constructor
    · intro h
      by_contra! hle
      have := Nat.mul_le_mul (Nat.succ_le_succ hle) (Nat.succ_le_succ hle)
      nlinarith
    · intro h
      exact (Nat.mul_le_mul h h).trans (Nat.le_add_right _ _)
  change (∑ i : Fin (code m t), if (i.val + 1) * (i.val + 1) ≤ code m t then 1 else 0) = k
  simp_rw [iff]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0)]
  rw [← Finset.sum_filter]
  have he : (Finset.range (code m t)).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [he]

@[simp] theorem left_code (m t : Nat) : left (code m t) = m := by
  rw [left, root_code, code, Nat.add_sub_cancel_left]

@[simp] theorem right_code (m t : Nat) : right (code m t) = t := by
  rw [right, left_code, root_code, Nat.add_sub_cancel_left]

theorem decode_counts {A : Type} {s : A → List Bool} {n : A → Nat} (hn : Counts s n) :
    Counts s (fun a => left (n a)) ∧ Counts s (fun a => right (n a)) := by
  have hi := (Counts.column s n).add (Counts.constant _ 1)
  have hr : Counts s (fun a => root (n a)) := by
    refine (hn.filter (fun a i => decide ((i.val + 1) * (i.val + 1) ≤ n a)) ?_).same ?_
    · exact (hi.mul hi).le (hn.row n)
    · intro a
      simp only [root, decide_eq_true_eq]
  have hl := hn.sub (hr.mul hr)
  exact ⟨hl, hr.sub hl⟩

def Tally (L : List Bool → Prop) := ∀ w, L w → w = List.replicate w.length true

def language (full : Nat → Nat → Prop) (w : List Bool) : Prop :=
  w = List.replicate w.length true ∧ full (left w.length) (right w.length)

@[simp] theorem language_code (full : Nat → Nat → Prop) (m t : Nat) :
    language full (List.replicate (code m t) true) ↔ full m t := by simp [language]

/-- The same table of admissible thresholds serves every language. Only
the query length bound and the second-level verification depend on L. -/
def Uses (B : Polynomial Nat) (full : Nat → Nat → Prop) (L : List Bool → Prop) : Prop :=
  ∃ (cap : Polynomial Nat) (acc : List Bool → Prop), InSigmaTwo acc ∧ ∀ w : List Bool,
    L w ↔ ∃ tag : Fin (B.eval (cap.eval w.length)),
      full (cap.eval w.length) tag.val ∧ acc (frame w (ThresholdEncoding.unary tag.val))

/-- Encode the universal challenge and existential reply of a table
coverage test as a single tally language. -/
theorem coverage_pi_two {p q : Nat → Nat}
    (sizes : ∀ {A : Type} {s : A → List Bool} {m : A → Nat}, Counts s m →
      Counts s (fun a => p (m a)) ∧ Counts s (fun a => q (m a)))
    (test : (m : Nat) → Nat → Transcript (p m) → Transcript (q m) → Bool)
    (timed : ∀ {A : Type} {s : A → List Bool} {m t : A → Nat},
      Counts s m → Counts s t → ∀ (x : ∀ a, Transcript (p (m a))) (y : ∀ a, Transcript (q (m a))),
      Writes s (fun a => List.ofFn (x a)) → Writes s (fun a => List.ofFn (y a)) →
      Tests s (fun a => test (m a) (t a) (x a) (y a))) :
    InPiTwo (language (fun m t => ∀ x, ∃ y, test m t x y = true)) := by
  have hm := (decode_counts (Writes.input (id : List Bool → List Bool)).length).1
  obtain ⟨hx, hy⟩ := sizes hm
  refine UniformTwo.padded (p := fun n => p (left n)) (q := fun n => q (left n)) hx hy
    (fun w x y => !(decide (w = List.replicate w.length true) &&
      test (left w.length) (right w.length) x y)) ?_ ?_
  · intro A s w x y hw hX hY
    obtain ⟨hl, hr⟩ := decode_counts hw.length
    exact ((hw.equalWord hw.length).and (timed hl hr x y hX hY)).not
  · intro w
    simp only [language, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h : w = List.replicate w.length true
    · simp only [eq_true h, true_and, not_forall, not_exists, not_true_eq_false, false_or, Bool.not_eq_true]
    · simp only [h, false_and, not_false_eq_true, true_or, implies_true]
      exact iff_of_true trivial ⟨fun _ => false, trivial⟩

end NPOracle.H2Lowness.ParityFilter
