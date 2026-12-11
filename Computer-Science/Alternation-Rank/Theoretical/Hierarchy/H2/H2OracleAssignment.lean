import Theoretical.Hierarchy.H2.H2OracleLayers
import Theoretical.Semantic.SemanticGraphE3
import Mathlib.Data.Finsupp.Encodable

namespace NPOracle.H2Closure.Layered

open Exposure Polynomial Finset

noncomputable section

/-- One advice string is shared by the runs on all 2^n inputs.
The set of questions can include proposed final answers. The stability
condition only compares answers on the questions of the first run. -/
structure Scheme where
  bits : Polynomial Nat
  cost : Polynomial Nat
  depth : Nat → Nat
  queries : ∀ n, Transcript (bits.eval n) → Answers → Finset Word
  decision : ∀ n, Transcript (bits.eval n) → Answers → Transcript n → Bool
  count : ∀ n a g, (queries n a g).card ≤ 2^n * cost.eval n
  length : ∀ n a g w, w ∈ queries n a g → w.length < depth n
  stable : ∀ n a g f, (∀ w ∈ queries n a g, g w = f w) →
    queries n a g = queries n a f ∧ decision n a g = decision n a f

variable (F : Rule) (D : Data) (S : Scheme)

def found (n : Nat) (a : Transcript (S.bits.eval n)) (x : Transcript n) :=
  ∃ w ∈ S.queries n a (oracle F D), addr w = input x ∧ oracle F D w = true

/-- If all new positive answers lie in s, even pooling across inputs
cannot reveal more than |s| of the requested certificates. -/
private theorem found_le {n : Nat} (a : Transcript (S.bits.eval n)) (s : Finset Word)
    (sub : ∀ w ∈ S.queries n a (oracle F D), (addr w).length = n+1 →
      oracle F D w = true → w ∈ s) :
    eventCount _ (found F D S n a) ≤ s.card := by
  classical
  unfold eventCount
  refine (card_le_card_of_injOn input ?_ input_inj.injOn).trans (card_image_le (f := addr) (s := s))
  intro x hx
  obtain ⟨w, hw, link, yes⟩ := (mem_filter.mp hx).2
  exact mem_image.mpr ⟨w, sub w hw (by rw [link, input_length]) yes, link⟩

private theorem large (p : Polynomial Nat) (floor : Nat) :
    ∃ n ≥ floor, p.eval n < 2^n := by
  obtain ⟨cut, h⟩ := SemanticGraph.poly_lt_two_pow (4*p)
  let n := max cut floor
  specialize h n (le_max_left ..)
  rw [eval_mul, eval_ofNat, pow_add, show 2^2 = 4 by rfl] at h
  exact ⟨n, le_max_right .., by omega⟩

def hard (Q : Polynomial Nat) (n : Nat) :=
  ∀ a, S.decision n a (oracle F D) ≠ (fun x => (D (input x)).1) ∧
    eventCount _ (found F D S n a) ≤ S.bits.eval n ∧
    Q.eval n * eventCount _ (found F D S n a) < 2^n

private theorem sample (Q : Polynomial Nat) (floor : Nat) :
    ∃ n ≥ floor, 0 < n ∧
      (∀ a g, (S.queries n a g).card + 1 ≤ 2^(2*n)) ∧
      Fintype.card (Transcript (S.bits.eval n)) * (2^(2*n))^(S.bits.eval n + 1) <
        (2^(3*n))^(S.bits.eval n + 1) ∧
      Fintype.card (Transcript (S.bits.eval n)) * (2^(2*n))^(S.bits.eval n + 1) <
        2^(2^n) ∧ Q.eval n * S.bits.eval n < 2^n := by
  let p := S.cost + 1 + (S.bits + 2*X*(S.bits+1)) + Q*S.bits
  obtain ⟨n, hn, lt⟩ := large p (floor+1)
  simp only [p, eval_add, eval_mul, eval_X, eval_ofNat, eval_one] at lt
  refine ⟨n, by omega, by omega, fun a g => ?_, ?_, ?_, by omega⟩
  · have pos : 0 < 2^n := by positivity
    have h := Nat.mul_le_mul_left (2^n) (show S.cost.eval n + 1 ≤ 2^n by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [two_mul, pow_add]
    have := S.count n a g
    omega
  · simp only [Transcript, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  · simp only [Transcript, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- A finite extension fixes a failure for every further extension,
simultaneously for all strings of advice of this length. -/
theorem stage (Q : Polynomial Nat) (floor : Nat) :
    ∃ (E : Data) (d n : Nat), floor < d ∧ Same D E floor ∧ floor ≤ n ∧
      ∀ H : Data, Same E H d → hard F H S Q n := by
  obtain ⟨n, ge, _, bound, few, small, low⟩ := sample S Q floor
  let d := max (n+2) (S.depth n)
  have height : n+1 < d := le_max_left (n+2) (S.depth n)
  obtain ⟨E, old, sel⟩ := choose_layer F D (S.queries n) height.le (S.decision n) bound few small
  refine ⟨E, d, n, by omega, fun x h => old x (by omega), ge, fun H agree a => ?_⟩
  obtain ⟨s, card, _, ok, wrong⟩ := sel a
  let base := cut F D (n+1)
  let sim := extend base s
  have same_run (w) (hw : w ∈ S.queries n a sim) : sim w = oracle F H w := by
    have hw' := (S.length n a sim w hw).trans_le (le_max_right (n+2) (S.depth n))
    refine (ok w hw).trans ?_
    rw [cut_same F E agree, cut_eq]
    by_cases h : (addr w).length < d
    · rw [ite_eq_left h]
    rw [ite_eq_right h]
    exact (Bool.eq_false_iff.mpr fun yes => h ((short F H yes).trans_lt hw')).symm
  obtain ⟨queries, decision⟩ := S.stable n a sim _ same_run
  have hit : eventCount _ (found F H S n a) ≤ S.bits.eval n := by
    refine (found_le F H S a s ?_).trans (Nat.le_of_lt_succ card)
    intro w hw len yes
    rw [← queries] at hw
    have claim : sim w = true := (same_run w hw).trans yes
    simpa only [sim, extend, base, cut_eq, len, lt_self_iff_false, ite_false,
      Bool.false_or, decide_eq_true_eq] using claim
  refine ⟨?_, hit, (Nat.mul_le_mul_left _ hit).trans_lt low⟩
  have he : (fun x : Transcript n => (E (input x)).1) = fun x => (H (input x)).1 := by
    funext x
    rw [agree (input x) (by rw [input_length]; exact height)]
  rw [← decision, ← he]
  exact wrong

private theorem meet (P : Nat → Data → Prop)
    (dense : ∀ i D h, ∃ E : Data, ∃ d, h < d ∧ Same D E h ∧
      ∀ H, Same E H d → P i H) : ∃ E, ∀ i, P i E := by
  choose next size good using dense
  let chain : Nat → Data × Nat := Nat.rec (motive := fun _ => Data × Nat)
    (fun _ => (false, []), 0) (fun i z => (next i z.1 z.2, size i z.1 z.2))
  have step (i) : (chain i).2 < (chain (i+1)).2 ∧
      Same (chain i).1 (chain (i+1)).1 (chain i).2 ∧
      ∀ H, Same (chain (i+1)).1 H (chain (i+1)).2 → P i H :=
    good i (chain i).1 (chain i).2
  have grow : StrictMono fun i => (chain i).2 := strictMono_nat_of_lt_succ fun i => (step i).1
  have old (i j : Nat) (le : i ≤ j) : Same (chain i).1 (chain j).1 (chain i).2 := by
    induction j, le using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j le ih =>
      exact fun x hx => (ih x hx).trans ((step j).2.1 x (hx.trans_le (grow.monotone le)))
  let E : Data := fun x => (chain (x.length+1)).1 x
  have fix (i) : Same (chain i).1 E (chain i).2 := by
    intro x h
    have short : x.length < (chain (x.length+1)).2 := grow.id_le _
    exact (old i (max i (x.length+1)) (le_max_left ..) x h).trans
      (old _ _ (le_max_right ..) x short).symm
  exact ⟨E, fun i => (step i).2.2 E (fix (i+1))⟩

theorem poly_countable : Countable (Polynomial Nat) := by
  let f : Polynomial Nat → (Nat →₀ Nat) := fun p => p.toFinsupp.coeff
  apply Function.Injective.countable (f := f)
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ eq
  change a = b at eq
  rw [eq]

/-- One layered oracle handles the entire collection of algorithms,
every polynomial rate and every finite cutoff. -/
theorem diagonal {I : Type} [Countable I] (family : I → Scheme) :
    ∃ E : Data, ∀ i (Q : Polynomial Nat) (floor : Nat), ∃ n ≥ floor,
      hard F E (family i) Q n := by
  classical
  by_cases ne : Nonempty I
  · let _ := ne
    let _ := poly_countable
    obtain ⟨task, onto⟩ := exists_surjective_nat (I × Polynomial Nat × Nat)
    let P (i : Nat) (E : Data) := ∃ n ≥ (task i).2.2, hard F E (family (task i).1) (task i).2.1 n
    have dense (i : Nat) (D : Data) (h : Nat) : ∃ E : Data, ∃ d, h < d ∧ Same D E h ∧
        ∀ H, Same E H d → P i H := by
      obtain ⟨E, d, n, hd, same, hn, good⟩ :=
        stage F D (family (task i).1) (task i).2.1 (max h (task i).2.2)
      refine ⟨E,d,by omega,fun x hx => same x (by omega),fun H fix => ?_⟩
      exact ⟨n, by omega, good H fix⟩
    obtain ⟨E, ok⟩ := meet P dense
    refine ⟨E, fun i Q floor => ?_⟩
    obtain ⟨j, eq⟩ := onto (i, Q, floor)
    simpa [P, eq] using ok j
  exact ⟨fun _ => (false, []), fun i => (ne ⟨i⟩).elim⟩

end
end NPOracle.H2Closure.Layered
