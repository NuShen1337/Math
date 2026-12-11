import Theoretical.LocalCert.LocalCertCouplingModel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NPOracle.LocalCert

section BasicDistribution

variable {Query Outcome : Type}

theorem bern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

theorem bern_sum_one (p : ℝ) : bern p true + bern p false = 1 := by
  simp [bern]

theorem execProb_nonneg [DecidableEq Outcome] {p : Query → ℝ} (hp : ValidProb p) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (y : Outcome), 0 ≤ execProb p T y
  | 0, .leaf out, y => by simp only [execProb]; split <;> norm_num
  | _ + 1, .query z next, y =>
      add_nonneg
        (mul_nonneg (hp z).1 (execProb_nonneg hp (next true) y))
        (mul_nonneg (sub_nonneg.mpr (hp z).2) (execProb_nonneg hp (next false) y))

theorem execProb_sum_one [Fintype Outcome] [DecidableEq Outcome] (p : Query → ℝ) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q), (∑ y : Outcome, execProb p T y) = 1
  | 0, .leaf out => by simp [execProb]
  | _ + 1, .query z next => by
      simp only [execProb, Finset.sum_add_distrib, ← Finset.mul_sum,
        execProb_sum_one p (next true), execProb_sum_one p (next false)]
      ring

theorem execExpect_nonneg {p : Query → ℝ} (hp : ValidProb p) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) {f : QueryTranscript Query Outcome q → ℝ},
      (∀ x, 0 ≤ f x) → 0 ≤ execExpect p T f
  | 0, .leaf _, _, hf => hf _
  | _ + 1, .query z next, _, hf =>
      add_nonneg
        (mul_nonneg (hp z).1 (execExpect_nonneg hp (next true) fun _ => hf _))
        (mul_nonneg (sub_nonneg.mpr (hp z).2) (execExpect_nonneg hp (next false) fun _ => hf _))

theorem execExpect_const (p : Query → ℝ) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (c : ℝ),
      execExpect p T (fun _ => c) = c
  | 0, .leaf _, _ => rfl
  | _ + 1, .query z next, c => by
      simp only [execExpect, execExpect_const p (next true) c, execExpect_const p (next false) c]
      ring

theorem execExpect_add (p : Query → ℝ) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (f g : QueryTranscript Query Outcome q → ℝ),
      execExpect p T (fun x => f x + g x) = execExpect p T f + execExpect p T g
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .query z next, f, g => by
      simp only [execExpect, execExpect_add p (next true), execExpect_add p (next false)]
      ring

theorem execExpect_smul (p : Query → ℝ) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (c : ℝ) (f : QueryTranscript Query Outcome q → ℝ),
      execExpect p T (fun x => c * f x) = c * execExpect p T f
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .query z next, c, f => by
      simp only [execExpect, execExpect_smul p (next true) c, execExpect_smul p (next false) c]
      ring

theorem execExpect_mono {p : Query → ℝ} (hp : ValidProb p) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) {f g : QueryTranscript Query Outcome q → ℝ},
      (∀ x, f x ≤ g x) → execExpect p T f ≤ execExpect p T g
  | 0, .leaf _, _, _, h => h _
  | _ + 1, .query z next, _, _, h =>
      add_le_add
        (mul_le_mul_of_nonneg_left (execExpect_mono hp (next true) fun _ => h _) (hp z).1)
        (mul_le_mul_of_nonneg_left (execExpect_mono hp (next false) fun _ => h _) (sub_nonneg.mpr (hp z).2))

theorem execExpect_sum {ι : Type} (s : Finset ι) (p : Query → ℝ) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (f : ι → QueryTranscript Query Outcome q → ℝ),
      execExpect p T (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, execExpect p T (f i) := by
  classical
  intro q T f
  induction s using Finset.induction with
  | empty => simp [execExpect_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [execExpect_add, ih]

theorem execTranscriptProb_nonneg [DecidableEq Query] [DecidableEq Outcome]
    {p : Query → ℝ} (hp : ValidProb p) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (ty : QueryTranscript Query Outcome q),
      0 ≤ execTranscriptProb p T ty
  | 0, .leaf out, (_, y) => by simp only [execTranscriptProb]; split <;> norm_num
  | _ + 1, .query z next, (tr, y) => by
      simp only [execTranscriptProb]
      split
      · exact mul_nonneg (bern_nonneg (hp z).1 (hp z).2 _)
          (execTranscriptProb_nonneg hp (next _) _)
      · exact le_rfl

private def transcriptSuccEquiv (Query Outcome : Type) (q : Nat) :
    ((Query × Bool) × QueryTranscript Query Outcome q) ≃ QueryTranscript Query Outcome (q + 1) where
  toFun a := (Fin.cons a.1 a.2.1, a.2.2)
  invFun ty := ((ty.1 0), (Fin.tail ty.1, ty.2))
  left_inv a := by ext <;> simp
  right_inv ty := by
    apply Prod.ext
    · exact Fin.cons_self_tail ty.1
    · rfl

theorem execExpect_eq_sum [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome] (p : Query → ℝ) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (f : QueryTranscript Query Outcome q → ℝ),
      execExpect p T f = ∑ ty, execTranscriptProb p T ty * f ty
  | 0, .leaf out, f => by
      rw [Fintype.sum_prod_type]
      simp only [execExpect, execTranscriptProb, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have huniq : ∀ g : Fin 0 → Query × Bool, g = Fin.elim0 := fun g => funext fun i => i.elim0
      have : ∑ g : Fin 0 → Query × Bool, f (g, out) = f (Fin.elim0, out) := by
        rw [Finset.sum_eq_single Fin.elim0]
        · intro g _ hg; exact (hg (huniq g)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      exact this.symm
  | q + 1, .query z next, f => by
      rw [← Equiv.sum_comp (transcriptSuccEquiv Query Outcome q), Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp only [transcriptSuccEquiv, Equiv.coe_fn_mk, execTranscriptProb, Fin.cons_zero,
        Fin.tail_cons, ite_mul, zero_mul, Fintype.sum_bool, bern, ↓reduceIte, Bool.false_eq_true,
        mul_assoc, Finset.sum_add_distrib]
      have hite (b : Bool) (c : ℝ) :
          (∑ x : Query, ∑ ty : QueryTranscript Query Outcome q,
            if x = z then c * (execTranscriptProb p (next b) ty * f (Fin.cons (x, b) ty.1, ty.2)) else 0) =
          c * ∑ ty, execTranscriptProb p (next b) ty * f (Fin.cons (z, b) ty.1, ty.2) := by
        rw [Finset.sum_eq_single z]
        · simp [Finset.mul_sum]
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hite true (p z), hite false (1 - p z)]
      simp only [execExpect, execExpect_eq_sum p (next true), execExpect_eq_sum p (next false)]

theorem execTranscriptProb_sum_one [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome] (p : Query → ℝ) {q : Nat}
    (T : AdaptiveTree Query Outcome q) :
    (∑ ty, execTranscriptProb p T ty) = 1 := by
  simpa using (execExpect_eq_sum p T (fun _ => 1)).symm.trans (execExpect_const p T 1)

theorem stepQueryExpect_eq_sum [Fintype Query] [DecidableEq Query]
    (p : Query → ℝ) {q : Nat} (T : AdaptiveTree Query Outcome q) (i : Fin q) (g : Query → ℝ) :
    stepQueryExpect p T i g = ∑ z : Query, stepMarginal p T i z * g z := by
  unfold stepQueryExpect stepMarginal
  have hpt (ty : QueryTranscript Query Outcome q) :
      g (ty.1 i).1 = ∑ z : Query, (if (ty.1 i).1 = z then 1 else 0) * g z := by
    simp [ite_mul]
  calc
    execExpect p T (fun ty => g (ty.1 i).1)
        = execExpect p T (fun ty => ∑ z : Query, (if (ty.1 i).1 = z then 1 else 0) * g z) := by
          congr 1; funext ty; exact hpt ty
    _ = ∑ z : Query, execExpect p T (fun ty => g z * if (ty.1 i).1 = z then 1 else 0) := by
          rw [execExpect_sum]; refine Finset.sum_congr rfl fun z _ => by congr 1; funext _; ring
    _ = ∑ z : Query, execExpect p T (fun ty => if (ty.1 i).1 = z then 1 else 0) * g z := by
          refine Finset.sum_congr rfl fun z _ => by rw [execExpect_smul, mul_comm]

theorem stepMarginal_nonneg [DecidableEq Query] {p : Query → ℝ} (hp : ValidProb p) {q : Nat}
    (T : AdaptiveTree Query Outcome q) (i : Fin q) (z : Query) :
    0 ≤ stepMarginal p T i z :=
  execExpect_nonneg hp T fun _ => by dsimp only; split <;> norm_num

theorem stepMarginal_sum_one [Fintype Query] [DecidableEq Query] (p : Query → ℝ) {q : Nat}
    (T : AdaptiveTree Query Outcome q) (i : Fin q) :
    (∑ z : Query, stepMarginal p T i z) = 1 := by
  simpa [stepQueryExpect, execExpect_const] using (stepQueryExpect_eq_sum p T i (fun _ => 1)).symm

theorem occupancy_nonneg [DecidableEq Query] {p : Query → ℝ} (hp : ValidProb p) {q : Nat}
    (T : AdaptiveTree Query Outcome q) (z : Query) :
    0 ≤ occupancy p T z :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => stepMarginal_nonneg hp T i z)

theorem occupancy_sum_one [Fintype Query] [DecidableEq Query] (p : Query → ℝ) {q : Nat}
    (hq : 0 < q) (T : AdaptiveTree Query Outcome q) :
    (∑ z : Query, occupancy p T z) = 1 := by
  unfold occupancy
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [stepMarginal_sum_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

theorem tv_nonneg {α : Type} [Fintype α] (μ ν : α → ℝ) : 0 ≤ tv μ ν :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tv_bernoulli (p p' : ℝ) : tv (bernDist p) (bernDist p') = |p - p'| := by
  unfold tv bernDist bern
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rw [show (1 - p) - (1 - p') = -(p - p') by ring, abs_neg]
  ring

theorem tv_event_diff {α : Type} [Fintype α] (μ ν : α → ℝ)
    (hμ : (∑ x, μ x) = 1) (hν : (∑ x, ν x) = 1) (E : α → Prop) :
    |(∑ x, μ x * @ite ℝ (E x) (Classical.propDecidable _) 1 0) -
      (∑ x, ν x * @ite ℝ (E x) (Classical.propDecidable _) 1 0)| ≤ tv μ ν := by
  classical
  let s := (Finset.univ : Finset α).filter E
  have hdiff : (∑ x, μ x * @ite ℝ (E x) (Classical.propDecidable _) 1 0) -
      (∑ x, ν x * @ite ℝ (E x) (Classical.propDecidable _) 1 0) = ∑ x ∈ s, (μ x - ν x) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : E x <;> simp [h]
  have hcompl : (∑ x ∈ s, (μ x - ν x)) + (∑ x ∈ sᶜ, (μ x - ν x)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hμ, hν, sub_self]
  have h1 : |∑ x ∈ s, (μ x - ν x)| ≤ ∑ x ∈ s, |μ x - ν x| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ s, (μ x - ν x)| ≤ ∑ x ∈ sᶜ, |μ x - ν x| := by
    rw [show (∑ x ∈ s, (μ x - ν x)) = -(∑ x ∈ sᶜ, (μ x - ν x)) by linarith, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : (∑ x ∈ s, |μ x - ν x|) + (∑ x ∈ sᶜ, |μ x - ν x|) = ∑ x, |μ x - ν x| :=
    Finset.sum_add_sum_compl _ _
  rw [hdiff, tv]
  linarith

end BasicDistribution

section MaximalCoupling

variable {Query Outcome : Type}

/-- One-step adaptive expectation perturbation (maximal coupling).
If `f` takes values in `[0, 1]`, replacing stateless `Bernoulli(p)` by `Bernoulli(p')`
shifts the transcript expectation by at most `∑ i, E_{ν_i^p}[|p(Z_i) - p'(Z_i)|]`. -/
theorem execExpect_diff_le {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p') :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) {f : QueryTranscript Query Outcome q → ℝ},
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      |execExpect p T f - execExpect p' T f| ≤
        ∑ i : Fin q, stepQueryExpect p T i (fun z => |p z - p' z|)
  | 0, .leaf _, _, _ => by simp [execExpect]
  | q + 1, .query z next, f, hf => by
      let ft (ty : QueryTranscript Query Outcome q) := f (Fin.cons (z, true) ty.1, ty.2)
      let ff (ty : QueryTranscript Query Outcome q) := f (Fin.cons (z, false) ty.1, ty.2)
      have hft0 : 0 ≤ execExpect p' (next true) ft :=
        execExpect_nonneg hp' _ fun x => (hf _).1
      have hft1 : execExpect p' (next true) ft ≤ 1 :=
        (execExpect_mono hp' _ fun x => (hf _).2).trans_eq (execExpect_const _ _ 1)
      have hff0 : 0 ≤ execExpect p' (next false) ff :=
        execExpect_nonneg hp' _ fun x => (hf _).1
      have hff1 : execExpect p' (next false) ff ≤ 1 :=
        (execExpect_mono hp' _ fun x => (hf _).2).trans_eq (execExpect_const _ _ 1)
      have hdiff1 : |execExpect p' (next true) ft - execExpect p' (next false) ff| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have iht := execExpect_diff_le hp hp' (next true) (f := ft) fun _ => hf _
      have ihf := execExpect_diff_le hp hp' (next false) (f := ff) fun _ => hf _
      have hsplit : execExpect p (.query z next) f - execExpect p' (.query z next) f =
          (p z - p' z) * (execExpect p' (next true) ft - execExpect p' (next false) ff) +
          (p z * (execExpect p (next true) ft - execExpect p' (next true) ft) +
           (1 - p z) * (execExpect p (next false) ff - execExpect p' (next false) ff)) := by
        simp only [execExpect, ft, ff]; ring
      rw [hsplit]
      calc
        _ ≤ |(p z - p' z) * (execExpect p' (next true) ft - execExpect p' (next false) ff)| +
            |p z * (execExpect p (next true) ft - execExpect p' (next true) ft) +
             (1 - p z) * (execExpect p (next false) ff - execExpect p' (next false) ff)| :=
          abs_add_le _ _
        _ ≤ |p z - p' z| * 1 +
            (p z * |execExpect p (next true) ft - execExpect p' (next true) ft| +
             (1 - p z) * |execExpect p (next false) ff - execExpect p' (next false) ff|) := by
          refine add_le_add ?_ ?_
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)
          · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (hp z).1]
            · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hp z).2)]
        _ ≤ |p z - p' z| +
            (p z * (∑ i : Fin q, stepQueryExpect p (next true) i (fun w => |p w - p' w|)) +
             (1 - p z) * (∑ i : Fin q, stepQueryExpect p (next false) i (fun w => |p w - p' w|))) := by
          rw [mul_one]
          exact add_le_add le_rfl (add_le_add
            (mul_le_mul_of_nonneg_left iht (hp z).1)
            (mul_le_mul_of_nonneg_left ihf (sub_nonneg.mpr (hp z).2)))
        _ = ∑ i : Fin (q + 1), stepQueryExpect p (.query z next) i (fun w => |p w - p' w|) := by
          rw [Fin.sum_univ_succ]
          congr 1
          · simp only [stepQueryExpect, Fin.cons_zero, execExpect, execExpect_const]
            ring
          · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [stepQueryExpect, execExpect]

/-- Maximal coupling TV transfer across adaptive transcripts (§B.7):
`TV(Transcript(T^p), Transcript(T^{p'})) ≤ ∑ i, ∑ z, ν_i^p(z) * |p z - p' z|`. -/
theorem tv_transcript_le [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome]
    {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (T : AdaptiveTree Query Outcome q) :
    tv (execTranscriptProb p T) (execTranscriptProb p' T) ≤
      ∑ i : Fin q, ∑ z : Query, stepMarginal p T i z * |p z - p' z| := by
  classical
  let E (ty : QueryTranscript Query Outcome q) : Prop :=
    execTranscriptProb p' T ty ≤ execTranscriptProb p T ty
  let f (ty : QueryTranscript Query Outcome q) : ℝ :=
    @ite ℝ (E ty) (Classical.propDecidable _) 1 0
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    dsimp [f]; split <;> norm_num
  have hdiff := execExpect_diff_le hp hp' T hf
  have hscheffe : tv (execTranscriptProb p T) (execTranscriptProb p' T) =
      execExpect p T f - execExpect p' T f := by
    rw [execExpect_eq_sum, execExpect_eq_sum, ← Finset.sum_sub_distrib, tv]
    have hsum0 : (∑ x, (execTranscriptProb p T x - execTranscriptProb p' T x)) = 0 := by
      rw [Finset.sum_sub_distrib, execTranscriptProb_sum_one, execTranscriptProb_sum_one, sub_self]
    have hpt (x : QueryTranscript Query Outcome q) :
        |execTranscriptProb p T x - execTranscriptProb p' T x| =
          2 * (execTranscriptProb p T x * f x - execTranscriptProb p' T x * f x) -
            (execTranscriptProb p T x - execTranscriptProb p' T x) := by
      by_cases hx : E x
      · simp only [f, ite_eq_left hx, mul_one]
        rw [abs_of_nonneg (sub_nonneg.mpr hx)]; ring
      · simp only [f, ite_eq_right hx, mul_zero, sub_self]
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]; ring
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0, sub_zero]
    ring
  rw [hscheffe]
  refine (le_abs_self _ |>.trans hdiff).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => stepQueryExpect_eq_sum p T i (fun z => |p z - p' z|)

/-- Occupancy-distribution form of maximal coupling TV transfer (§B.7). -/
theorem tv_transcript_le_occupancy [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome]
    {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (hq : 0 < q) (T : AdaptiveTree Query Outcome q) :
    tv (execTranscriptProb p T) (execTranscriptProb p' T) ≤
      (q : ℝ) * ∑ z : Query, occupancy p T z * |p z - p' z| := by
  refine (tv_transcript_le hp hp' T).trans_eq ?_
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold occupancy
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc]
  field_simp
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul ..).symm

/-- Averaged over any finite random tape `Ω`, maximal coupling TV transfer still holds. -/
theorem avg_tv_transcript_le {Ω : Type} [Fintype Ω] [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome]
    {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (hq : 0 < q) (T : Ω → AdaptiveTree Query Outcome q) :
    tv (avgTranscriptProb p T) (avgTranscriptProb p' T) ≤
      (q : ℝ) * ∑ z : Query, avgOccupancy p T z * |p z - p' z| := by
  by_cases hΩ : Fintype.card Ω = 0
  · simp [tv, avgTranscriptProb, avgOccupancy, avgStepMarginal, hΩ]
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΩ
  have htri : tv (avgTranscriptProb p T) (avgTranscriptProb p' T) ≤
      (∑ ω : Ω, tv (execTranscriptProb p (T ω)) (execTranscriptProb p' (T ω))) /
        (Fintype.card Ω : ℝ) := by
    unfold tv avgTranscriptProb
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ty _ => ?_) (by norm_num)
    rw [← sub_div, abs_div, abs_of_pos hc, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc.le
  refine htri.trans ?_
  have hsum := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) fun ω _ =>
      tv_transcript_le_occupancy hp hp' hq (T ω)) hc.le
  refine hsum.trans_eq ?_
  unfold occupancy avgOccupancy avgStepMarginal
  have h1 : (∑ ω : Ω, (q : ℝ) * ∑ z : Query, ((1 / (q : ℝ)) * ∑ i : Fin q, stepMarginal p (T ω) i z) * |p z - p' z|) /
      (Fintype.card Ω : ℝ) =
      ∑ ω : Ω, ∑ z : Query, ∑ i : Fin q, stepMarginal p (T ω) i z * |p z - p' z| / (Fintype.card Ω : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hq', one_mul, Finset.sum_mul, Finset.sum_div]
  have h2 : (q : ℝ) * ∑ z : Query,
      ((1 / (q : ℝ)) * ∑ i : Fin q, (∑ ω : Ω, stepMarginal p (T ω) i z) / (Fintype.card Ω : ℝ)) * |p z - p' z| =
      ∑ z : Query, ∑ i : Fin q, ∑ ω : Ω, stepMarginal p (T ω) i z * |p z - p' z| / (Fintype.card Ω : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hq', one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => div_mul_eq_mul_div _ _ _
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_comm

theorem avgExecExpect_diff_le {Ω : Type} [Fintype Ω]
    {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (T : Ω → AdaptiveTree Query Outcome q)
    {f : Ω → QueryTranscript Query Outcome q → ℝ}
    (hf : ∀ ω x, 0 ≤ f ω x ∧ f ω x ≤ 1) :
    |avgExecExpect p T f - avgExecExpect p' T f| ≤
      ∑ i : Fin q, avgStepQueryExpect p T i (fun z => |p z - p' z|) := by
  by_cases hΩ : Fintype.card Ω = 0
  · simp [avgExecExpect, avgStepQueryExpect, hΩ]
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΩ
  unfold avgExecExpect avgStepQueryExpect
  rw [← sub_div, abs_div, abs_of_pos hc, ← Finset.sum_sub_distrib, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hc.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun ω _ => execExpect_diff_le hp hp' (T ω) (hf ω)

/-- Variable-query `OracleDecision` expectation helpers and maximal coupling. -/
theorem decisionExpect_nonneg {p : Query → ℝ} (hp : ValidProb p) :
    ∀ (d : OracleDecision Query Outcome) {f : List (Query × Bool) × Outcome → ℝ},
      (∀ x, 0 ≤ f x) → 0 ≤ decisionExpect p d f
  | .result _, _, hf => hf _
  | .ask z next, _, hf =>
      add_nonneg
        (mul_nonneg (hp z).1 (decisionExpect_nonneg hp (next true) fun _ => hf _))
        (mul_nonneg (sub_nonneg.mpr (hp z).2) (decisionExpect_nonneg hp (next false) fun _ => hf _))

theorem decisionExpect_const (p : Query → ℝ) :
    ∀ (d : OracleDecision Query Outcome) (c : ℝ), decisionExpect p d (fun _ => c) = c
  | .result _, _ => rfl
  | .ask z next, c => by
      simp only [decisionExpect, decisionExpect_const p (next true) c,
        decisionExpect_const p (next false) c]
      ring

theorem decisionExpect_mono {p : Query → ℝ} (hp : ValidProb p) :
    ∀ (d : OracleDecision Query Outcome) {f g : List (Query × Bool) × Outcome → ℝ},
      (∀ x, f x ≤ g x) → decisionExpect p d f ≤ decisionExpect p d g
  | .result _, _, _, h => h _
  | .ask z next, _, _, h =>
      add_le_add
        (mul_le_mul_of_nonneg_left (decisionExpect_mono hp (next true) fun _ => h _) (hp z).1)
        (mul_le_mul_of_nonneg_left (decisionExpect_mono hp (next false) fun _ => h _)
          (sub_nonneg.mpr (hp z).2))

theorem countingExpect_nonneg {p : Query → ℝ} (hp : ValidProb p) :
    ∀ (d : OracleDecision Query Outcome) {g : Query → ℝ},
      (∀ z, 0 ≤ g z) → 0 ≤ countingExpect p d g
  | .result _, _, _ => le_rfl
  | .ask z next, _, hg =>
      add_nonneg
        (add_nonneg (hg z) (mul_nonneg (hp z).1 (countingExpect_nonneg hp (next true) hg)))
        (mul_nonneg (sub_nonneg.mpr (hp z).2) (countingExpect_nonneg hp (next false) hg))

theorem countingExpect_eq_sum [Fintype Query] [DecidableEq Query] (p : Query → ℝ) :
    ∀ (d : OracleDecision Query Outcome) (g : Query → ℝ),
      countingExpect p d g = ∑ z : Query, countingMeasure p d z * g z
  | .result _, _ => by simp [countingExpect, countingMeasure]
  | .ask z next, g => by
      simp only [countingExpect, countingMeasure, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [countingExpect_eq_sum p (next true) g, countingExpect_eq_sum p (next false) g]
      rfl

/-- Maximal coupling bound for variable-depth `OracleDecision` trees using the
counting measure `Λ` (§B.5, §B.7). -/
theorem decisionExpect_diff_le {p p' : Query → ℝ} (hp : ValidProb p) (hp' : ValidProb p') :
    ∀ (d : OracleDecision Query Outcome) {f : List (Query × Bool) × Outcome → ℝ},
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      |decisionExpect p d f - decisionExpect p' d f| ≤
        countingExpect p d (fun z => |p z - p' z|)
  | .result _, _, _ => by simp [decisionExpect, countingExpect]
  | .ask z next, f, hf => by
      let ft (ty : List (Query × Bool) × Outcome) := f ((z, true) :: ty.1, ty.2)
      let ff (ty : List (Query × Bool) × Outcome) := f ((z, false) :: ty.1, ty.2)
      have hft0 : 0 ≤ decisionExpect p' (next true) ft :=
        decisionExpect_nonneg hp' _ fun _ => (hf _).1
      have hft1 : decisionExpect p' (next true) ft ≤ 1 :=
        (decisionExpect_mono hp' _ fun _ => (hf _).2).trans_eq (decisionExpect_const _ _ 1)
      have hff0 : 0 ≤ decisionExpect p' (next false) ff :=
        decisionExpect_nonneg hp' _ fun _ => (hf _).1
      have hff1 : decisionExpect p' (next false) ff ≤ 1 :=
        (decisionExpect_mono hp' _ fun _ => (hf _).2).trans_eq (decisionExpect_const _ _ 1)
      have hdiff1 : |decisionExpect p' (next true) ft - decisionExpect p' (next false) ff| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have iht := decisionExpect_diff_le hp hp' (next true) (f := ft) fun _ => hf _
      have ihf := decisionExpect_diff_le hp hp' (next false) (f := ff) fun _ => hf _
      have hsplit : decisionExpect p (.ask z next) f - decisionExpect p' (.ask z next) f =
          (p z - p' z) * (decisionExpect p' (next true) ft - decisionExpect p' (next false) ff) +
          (p z * (decisionExpect p (next true) ft - decisionExpect p' (next true) ft) +
           (1 - p z) * (decisionExpect p (next false) ff - decisionExpect p' (next false) ff)) := by
        simp only [decisionExpect, ft, ff]; ring
      rw [hsplit, countingExpect]
      calc
        _ ≤ |p z - p' z| * 1 +
            (p z * |decisionExpect p (next true) ft - decisionExpect p' (next true) ft| +
             (1 - p z) * |decisionExpect p (next false) ff - decisionExpect p' (next false) ff|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)
          · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (hp z).1]
            · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hp z).2)]
        _ ≤ _ := by
          rw [mul_one, add_assoc]
          exact add_le_add le_rfl (add_le_add
            (mul_le_mul_of_nonneg_left iht (hp z).1)
            (mul_le_mul_of_nonneg_left ihf (sub_nonneg.mpr (hp z).2)))

theorem decisionHitProb_le_counting {p : Query → ℝ} (hp : ValidProb p) (bad : Query → Prop) :
    ∀ (d : OracleDecision Query Outcome),
      decisionHitProb p bad d ≤
        countingExpect p d (fun z => @ite ℝ (bad z) (Classical.propDecidable _) 1 0) := by
  classical
  have haux : ∀ (d : OracleDecision Query Outcome) (flag : Bool),
      decisionExpect p d (fun ty =>
        @ite ℝ (flag = true ∨ ∃ zb ∈ ty.1, bad zb.1) (Classical.propDecidable _) 1 0) ≤
      (if flag then 1 else countingExpect p d (fun z => if bad z then 1 else 0)) := by
    intro d
    induction d with
    | result y =>
      intro flag; cases flag <;> simp [decisionExpect, countingExpect]
    | ask z next ih =>
      intro flag
      cases flag with
      | true =>
        simp only [decisionExpect, true_or, ↓reduceIte, decisionExpect_const]
        linarith
      | false =>
        simp only [decisionExpect, Bool.false_eq_true, false_or, ↓reduceIte, countingExpect,
          List.mem_cons, exists_eq_or_imp]
        have hstep (b : Bool) :
            decisionExpect p (next b) (fun ty => if bad z ∨ ∃ a ∈ ty.1, bad a.1 then (1 : ℝ) else 0) =
            decisionExpect p (next b) (fun ty =>
              if (decide (bad z)) = true ∨ ∃ a ∈ ty.1, bad a.1 then (1 : ℝ) else 0) := by
          simp
        rw [hstep true, hstep false]
        by_cases hz : bad z
        · have ht : decisionExpect p (next true) (fun ty => if decide (bad z) = true ∨ ∃ a ∈ ty.1, bad a.1 then (1 : ℝ) else 0) ≤ 1 := by
            simpa [hz] using ih true true
          have hf : decisionExpect p (next false) (fun ty => if decide (bad z) = true ∨ ∃ a ∈ ty.1, bad a.1 then (1 : ℝ) else 0) ≤ 1 := by
            simpa [hz] using ih false true
          rw [ite_eq_left hz]
          have hcn : 0 ≤ p z * countingExpect p (next true) (fun z => if bad z then 1 else 0) +
              (1 - p z) * countingExpect p (next false) (fun z => if bad z then 1 else 0) :=
            add_nonneg
              (mul_nonneg (hp z).1 (countingExpect_nonneg hp _ fun _ => by split <;> norm_num))
              (mul_nonneg (sub_nonneg.mpr (hp z).2)
                (countingExpect_nonneg hp _ fun _ => by split <;> norm_num))
          have h1 := mul_le_mul_of_nonneg_left ht (hp z).1
          have h2 := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr (hp z).2)
          linarith only [h1, h2, hcn]
        · have ht : decisionExpect p (next true) (fun ty => if decide (bad z) = true ∨ ∃ a ∈ ty.1, bad a.1 then (1 : ℝ) else 0) ≤
              countingExpect p (next true) (fun z => if bad z then 1 else 0) := by
            simpa [hz] using ih true false
          have hf : decisionExpect p (next false) (fun ty => if decide (bad z) = true ∨ ∃ a ∈ ty.1, bad a.1 then (1 : ℝ) else 0) ≤
              countingExpect p (next false) (fun z => if bad z then 1 else 0) := by
            simpa [hz] using ih false false
          rw [ite_eq_right hz, zero_add]
          have h1 := mul_le_mul_of_nonneg_left ht (hp z).1
          have h2 := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr (hp z).2)
          linarith only [h1, h2]
  intro d
  simpa [decisionHitProb] using haux d false

theorem padTree_validProb {p : Query → ℝ} (hp : ValidProb p) : ValidProb (pOpt p)
  | none => by simp [pOpt]
  | some z => hp z

theorem padTree_execExpect (default : Outcome) (p : Query → ℝ) :
    ∀ (q : Nat) (d : OracleDecision Query Outcome) (_hd : decisionDepth d ≤ q)
      (f : List (Query × Bool) × Outcome → ℝ),
      execExpect (pOpt p) (padTree default q d)
        (fun ty => f (((List.ofFn ty.1).filterMap fun ob => ob.1.map (·, ob.2)), ty.2)) =
      decisionExpect p d f
  | 0, .result y, _, f => by simp [padTree, execExpect, decisionExpect]
  | 0, .ask _ _, hd, _ => by simp [decisionDepth] at hd
  | q + 1, .result y, _, f => by
      simp only [padTree, execExpect, pOpt, zero_mul, sub_zero, one_mul, zero_add,
        List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.filterMap_cons_none,
        Option.map_none]
      exact padTree_execExpect default p q (.result y) (Nat.zero_le _) f
  | q + 1, .ask z next, hd, f => by
      simp only [decisionDepth] at hd
      simp only [padTree, execExpect, pOpt, decisionExpect, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ]
      change p z * execExpect (pOpt p) (padTree default q (next true))
          (fun ty => f ((z, true) :: (List.ofFn ty.1).filterMap fun ob => ob.1.map (·, ob.2), ty.2)) +
        (1 - p z) * execExpect (pOpt p) (padTree default q (next false))
          (fun ty => f ((z, false) :: (List.ofFn ty.1).filterMap fun ob => ob.1.map (·, ob.2), ty.2)) = _
      rw [padTree_execExpect default p q (next true) (by omega) (fun ty => f ((z, true) :: ty.1, ty.2)),
          padTree_execExpect default p q (next false) (by omega) (fun ty => f ((z, false) :: ty.1, ty.2))]

theorem padTree_step_sum (default : Outcome) (p : Query → ℝ) :
    ∀ (q : Nat) (d : OracleDecision Query Outcome) (_hd : decisionDepth d ≤ q) (g : Query → ℝ),
      (∑ i : Fin q, stepQueryExpect (pOpt p) (padTree default q d) i
        (fun o => match o with | none => 0 | some z => g z)) = countingExpect p d g
  | 0, .result _, _, _ => by simp [countingExpect]
  | 0, .ask _ _, hd, _ => by simp [decisionDepth] at hd
  | q + 1, .result y, _, g => by
      rw [Fin.sum_univ_succ]
      simp only [padTree, stepQueryExpect, execExpect, pOpt, zero_mul, sub_zero, one_mul,
        zero_add, Fin.cons_zero, Fin.cons_succ, execExpect_const]
      exact padTree_step_sum default p q (.result y) (Nat.zero_le _) g
  | q + 1, .ask z next, hd, g => by
      simp only [decisionDepth] at hd
      rw [Fin.sum_univ_succ]
      have h0 : stepQueryExpect (pOpt p) (padTree default (q + 1) (.ask z next)) 0
          (fun o => match o with | none => 0 | some w => g w) = g z := by
        simp only [padTree, stepQueryExpect, execExpect, pOpt, Fin.cons_zero, execExpect_const]
        ring
      have hrest : (∑ i : Fin q, stepQueryExpect (pOpt p) (padTree default (q + 1) (.ask z next)) i.succ
          (fun o => match o with | none => 0 | some w => g w)) =
          p z * countingExpect p (next true) g + (1 - p z) * countingExpect p (next false) g := by
        simp only [padTree, stepQueryExpect, execExpect, pOpt, Fin.cons_succ,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [← padTree_step_sum default p q (next true) (by omega) g,
            ← padTree_step_sum default p q (next false) (by omega) g]
        rfl
      rw [h0, hrest, countingExpect, add_assoc]

end MaximalCoupling

section DiscreteThreshold

variable {Query Outcome : Type}

theorem thresh_nonneg (m : Nat) (k : Fin (2 ^ m)) : 0 ≤ thresh m k := by
  unfold thresh; positivity

theorem thresh_le_one (m : Nat) (k : Fin (2 ^ m)) : thresh m k ≤ 1 := by
  unfold thresh
  have hk : (k.val : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast k.isLt.le
  exact (div_le_one (by positivity)).mpr hk

theorem thresh_lt_one (m : Nat) (k : Fin (2 ^ m)) : thresh m k < 1 := by
  unfold thresh
  have hk : (k.val : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast k.isLt
  exact (div_lt_one (by positivity)).mpr hk

theorem eventCount_fin_lt_real (N : Nat) (y : ℝ) (_hy0 : 0 ≤ y) (hyN : y ≤ (N : ℝ)) :
    eventCount (Fin N) (fun k => (k.val : ℝ) < y) = ⌈y⌉₊ := by
  classical
  have hceil : ⌈y⌉₊ ≤ N := Nat.ceil_le.mpr hyN
  have hiff (k : Fin N) : (k.val : ℝ) < y ↔ k.val < ⌈y⌉₊ := by
    constructor
    · intro h
      by_contra hge
      have h1 : ⌈y⌉₊ ≤ k.val := Nat.le_of_not_lt hge
      have h2 : (⌈y⌉₊ : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil y]
    · intro h
      by_contra hge
      have h1 : y ≤ (k.val : ℝ) := le_of_not_gt hge
      exact (Nat.ceil_le.mpr h1).not_gt h
  unfold eventCount
  calc
    (Finset.univ.filter fun k : Fin N => (k.val : ℝ) < y).card
        = (Finset.univ.filter fun k : Fin N => k.val < ⌈y⌉₊).card := by
          congr 1; ext k; simp [hiff]
    _ = ((Finset.univ.filter fun k : Fin N => k.val < ⌈y⌉₊).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = (Finset.range ⌈y⌉₊).card := by
          congr 1; ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro ha; exact ⟨⟨a, ha.trans_le hceil⟩, ha, rfl⟩
    _ = ⌈y⌉₊ := Finset.card_range _

theorem discProb_bounds (m : Nat) (p : Query → ℝ) (z : Query) :
    0 ≤ discProb m p z ∧ discProb m p z ≤ 1 := by
  classical
  unfold discProb
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have hle : eventCount (Fin (2 ^ m)) (fun k => thresh m k < p z) ≤ 2 ^ m :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  exact_mod_cast hle

theorem discProb_valid (m : Nat) (p : Query → ℝ) : ValidProb (discProb m p) :=
  discProb_bounds m p

/-- Single-step discrete threshold TV error `|discProb m p z - p z| ≤ 2^{-m}` (§B.3.1). -/
theorem discProb_approx (m : Nat) (p : Query → ℝ) (z : Query)
    (hp0 : 0 ≤ p z) (hp1 : p z ≤ 1) :
    |discProb m p z - p z| ≤ 1 / (2 : ℝ) ^ m := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcnt : eventCount (Fin (2 ^ m)) (fun k => thresh m k < p z) = ⌈(2 : ℝ) ^ m * p z⌉₊ := by
    have heq : (fun k : Fin (2 ^ m) => thresh m k < p z) =
        fun k : Fin (2 ^ m) => (k.val : ℝ) < (2 : ℝ) ^ m * p z := by
      funext k; apply propext; unfold thresh; rw [div_lt_iff₀ hpos, mul_comm]
    rw [heq]
    exact eventCount_fin_lt_real (2 ^ m) ((2 : ℝ) ^ m * p z) (mul_nonneg hpos.le hp0)
      (by simpa [Nat.cast_pow] using mul_le_of_le_one_right hpos.le hp1)
  unfold discProb
  rw [hcnt, show (⌈(2 : ℝ) ^ m * p z⌉₊ : ℝ) / (2 : ℝ) ^ m - p z =
      ((⌈(2 : ℝ) ^ m * p z⌉₊ : ℝ) - (2 : ℝ) ^ m * p z) / (2 : ℝ) ^ m by field_simp]
  rw [abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact abs_le.mpr ⟨by linarith [Nat.le_ceil ((2 : ℝ) ^ m * p z)],
    by linarith [Nat.ceil_lt_add_one (mul_nonneg hpos.le hp0)]⟩

theorem discProb_pOpt_none (m : Nat) (p : Query → ℝ) :
    discProb m (pOpt p) none = 0 := by
  unfold discProb pOpt
  have h : (fun k : Fin (2 ^ m) => thresh m k < (0 : ℝ)) = fun _ => False :=
    funext fun k => propext (iff_false_intro (not_lt_of_ge (thresh_nonneg m k)))
  rw [h]; simp [eventCount]

/-- Evaluating `T` on independent uniform `m`-bit thresholds matches stateless
`Bernoulli(discProb m p)` execution (§B.3.1). -/
theorem disc_eval_eq_execExpect (m : Nat) (p : Query → ℝ) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (f : QueryTranscript Query Outcome q → ℝ),
      (∑ ks : Fin q → Fin (2 ^ m), f (evalDisc m p ks T)) / ((2 : ℝ) ^ m) ^ q =
        execExpect (discProb m p) T f
  | 0, .leaf out, f => by
      simp only [evalDisc, evalTreeDet, pow_zero, div_one, execExpect]
      rw [Finset.sum_eq_single Fin.elim0]
      · intro g _ hg; exact (hg (funext fun i => i.elim0)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  | q + 1, .query z next, f => by
      classical
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      let e : (Fin (2 ^ m) × (Fin q → Fin (2 ^ m))) ≃ (Fin (q + 1) → Fin (2 ^ m)) :=
        { toFun := fun a => Fin.cons a.1 a.2
          invFun := fun ks => (ks 0, Fin.tail ks)
          left_inv := fun _ => by ext <;> simp
          right_inv := fun ks => Fin.cons_self_tail ks }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, evalDisc, evalTreeDet, Fin.cons_zero, Fin.cons_succ]
      rw [pow_succ, ← div_div, Finset.sum_div]
      have hsplit (k : Fin (2 ^ m)) :
          (∑ rest : Fin q → Fin (2 ^ m),
            f (Fin.cons (z, discAnswer m p k z) (evalTreeDet (fun i => discAnswer m p (rest i)) (next (discAnswer m p k z))).1,
               (evalTreeDet (fun i => discAnswer m p (rest i)) (next (discAnswer m p k z))).2)) / ((2 : ℝ) ^ m) ^ q =
          if thresh m k < p z then
            execExpect (discProb m p) (next true) (fun ty => f (Fin.cons (z, true) ty.1, ty.2))
          else
            execExpect (discProb m p) (next false) (fun ty => f (Fin.cons (z, false) ty.1, ty.2)) := by
        by_cases hk : thresh m k < p z
        · have hb : discAnswer m p k z = true := @decide_eq_true _ (Classical.propDecidable _) hk
          rw [ite_eq_left hk]; simp only [hb]
          exact disc_eval_eq_execExpect m p (next true) (fun ty => f (Fin.cons (z, true) ty.1, ty.2))
        · have hb : discAnswer m p k z = false := @decide_eq_false _ (Classical.propDecidable _) hk
          rw [ite_eq_right hk]; simp only [hb]
          exact disc_eval_eq_execExpect m p (next false) (fun ty => f (Fin.cons (z, false) ty.1, ty.2))
      rw [Finset.sum_congr rfl fun k _ => hsplit k]
      set At := execExpect (discProb m p) (next true) (fun ty => f (Fin.cons (z, true) ty.1, ty.2))
      set Af := execExpect (discProb m p) (next false) (fun ty => f (Fin.cons (z, false) ty.1, ty.2))
      have hite (k : Fin (2 ^ m)) :
          (if thresh m k < p z then At else Af) =
            (if thresh m k < p z then (1 : ℝ) else 0) * (At - Af) + Af := by
        split <;> ring
      simp only [hite, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc, Nat.cast_pow, Nat.cast_ofNat]
      have hcnt : (∑ k : Fin (2 ^ m), if thresh m k < p z then (1 : ℝ) else 0) =
          (eventCount (Fin (2 ^ m)) (fun k => thresh m k < p z) : ℝ) := by
        simp [eventCount]
      rw [hcnt]
      simp only [execExpect, discProb, At, Af]
      field_simp [hpos.ne']
      ring

theorem disc_event_diff_le (m : Nat) {p : Query → ℝ} (hp : ValidProb p)
    {q : Nat} (T : AdaptiveTree Query Outcome q) (E : QueryTranscript Query Outcome q → Prop) :
    |(eventCount (Fin q → Fin (2 ^ m)) (fun ks => E (evalDisc m p ks T)) : ℝ) / ((2 : ℝ) ^ m) ^ q -
      execEventProb p T E| ≤ (q : ℝ) / (2 : ℝ) ^ m := by
  classical
  let f (ty : QueryTranscript Query Outcome q) : ℝ :=
    @ite ℝ (E ty) (Classical.propDecidable _) 1 0
  have h1 : (eventCount (Fin q → Fin (2 ^ m)) (fun ks => E (evalDisc m p ks T)) : ℝ) =
      ∑ ks : Fin q → Fin (2 ^ m), f (evalDisc m p ks T) := by
    simp [eventCount, f]
  rw [h1, disc_eval_eq_execExpect, abs_sub_comm]
  have hd := execExpect_diff_le hp (discProb_valid m p) T (f := f) (fun _ => by dsimp [f]; split <;> norm_num)
  refine hd.trans ?_
  calc
    ∑ i : Fin q, stepQueryExpect p T i (fun z => |p z - discProb m p z|)
        ≤ ∑ i : Fin q, stepQueryExpect p T i (fun _ => 1 / (2 : ℝ) ^ m) := by
          refine Finset.sum_le_sum fun i _ => execExpect_mono hp T fun ty => ?_
          dsimp only
          rw [abs_sub_comm]
          exact discProb_approx m p _ (hp _).1 (hp _).2
    _ = (q : ℝ) / (2 : ℝ) ^ m := by
          simp [stepQueryExpect, execExpect_const, div_eq_mul_inv]

/-- Single-step fuzzy-zone count: `Pr_k[|y - k / 2^m| ≤ 3 ε] ≤ 6 ε + 2 * 2^{-m}` (§B.3.5). -/
theorem fuzzy_single_count (m : Nat) (y ε : ℝ) (hε : 0 ≤ ε) :
    (eventCount (Fin (2 ^ m)) (fun k => |y - thresh m k| ≤ 3 * ε) : ℝ) ≤
      (6 * ε + 2 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m := by
  classical
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let N : ℝ := (2 : ℝ) ^ m
  have hNpos : 0 < N := hpos
  let lo : ℝ := N * y - 3 * ε * N
  let hi : ℝ := N * y + 3 * ε * N
  let a : Nat := ⌈max 0 lo⌉₊
  let b : Nat := ⌊hi⌋₊
  have hsub : (Finset.univ.filter fun k : Fin (2 ^ m) => |y - thresh m k| ≤ 3 * ε).image Fin.val ⊆
      Finset.Icc a b := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    have heq : y - thresh m k = (N * y - (k.val : ℝ)) / N := by unfold thresh; dsimp [N]; field_simp [hpos.ne']
    rw [heq, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, abs_le] at hk
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.ceil_le.mpr (max_le (Nat.cast_nonneg _) (by dsimp [lo]; linarith))
    · exact Nat.le_floor (by dsimp [hi]; linarith)
  have hcard : eventCount (Fin (2 ^ m)) (fun k => |y - thresh m k| ≤ 3 * ε) ≤ b + 1 - a := by
    unfold eventCount
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    exact (Finset.card_le_card hsub).trans_eq (Nat.card_Icc a b)
  by_cases hhi0 : 0 ≤ hi
  · by_cases hab : a ≤ b
    · have hcardR : (eventCount (Fin (2 ^ m)) (fun k => |y - thresh m k| ≤ 3 * ε) : ℝ) ≤
          (b : ℝ) + 1 - (a : ℝ) := by
        have h2 := Nat.cast_le (α := ℝ).mpr hcard
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h2
        exact h2
      have hb_le : (b : ℝ) ≤ hi := Nat.floor_le hhi0
      have ha_ge : lo ≤ (a : ℝ) := (le_max_right 0 lo).trans (Nat.le_ceil _)
      calc
        (eventCount (Fin (2 ^ m)) (fun k => |y - thresh m k| ≤ 3 * ε) : ℝ)
            ≤ hi + 1 - lo := by linarith
        _ = 6 * ε * N + 1 := by dsimp [hi, lo]; ring
        _ ≤ (6 * ε + 2 / N) * N := by field_simp [hNpos.ne']; linarith
    · have hz : b + 1 - a = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz] at hcard
      have : eventCount (Fin (2 ^ m)) (fun k => |y - thresh m k| ≤ 3 * ε) = 0 := Nat.eq_zero_of_le_zero hcard
      rw [this, Nat.cast_zero]
      positivity
  · have hempty : (Finset.univ.filter fun k : Fin (2 ^ m) => |y - thresh m k| ≤ 3 * ε) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hk
      have heq : y - thresh m k = (N * y - (k.val : ℝ)) / N := by unfold thresh; dsimp [N]; field_simp [hpos.ne']
      rw [heq, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, abs_le] at hk
      linarith [Nat.cast_nonneg (α := ℝ) k.val]
    simp only [eventCount, hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Adaptive fuzzy-zone union bound across `q` steps (§B.3.5), ignoring queries where
`check z = False` (used to skip `none` padding ticks). -/
theorem fuzzy_tree_bound (m : Nat) (p : Query → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (check : Query → Prop) :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q),
      (eventCount (Fin q → Fin (2 ^ m)) (fun ks =>
        ∃ i : Fin q, let z := ((evalDisc m p ks T).1 i).1
          check z ∧ IsFuzzyAt m p ε z (ks i)) : ℝ) / ((2 : ℝ) ^ m) ^ q ≤
        (q : ℝ) * (6 * ε + 2 / (2 : ℝ) ^ m)
  | 0, .leaf _ => by simp [eventCount]
  | q + 1, .query z next => by
      classical
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      let E (ks : Fin (q + 1) → Fin (2 ^ m)) : Prop :=
        ∃ i : Fin (q + 1), let w := ((evalDisc m p ks (.query z next)).1 i).1
          check w ∧ IsFuzzyAt m p ε w (ks i)
      let e : (Fin (2 ^ m) × (Fin q → Fin (2 ^ m))) ≃ (Fin (q + 1) → Fin (2 ^ m)) :=
        { toFun := fun a => Fin.cons a.1 a.2
          invFun := fun ks => (ks 0, Fin.tail ks)
          left_inv := fun _ => by ext <;> simp
          right_inv := fun ks => Fin.cons_self_tail ks }
      have hcnt : (eventCount (Fin (q + 1) → Fin (2 ^ m)) E : ℝ) =
          ∑ k : Fin (2 ^ m), ∑ rest : Fin q → Fin (2 ^ m),
            if E (Fin.cons k rest) then (1 : ℝ) else 0 := by
        rw [eventCount, Finset.card_filter, Nat.cast_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun rest _ => ?_
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, e, Equiv.coe_fn_mk]
        exact if_congr Iff.rfl rfl rfl
      let Erest (k : Fin (2 ^ m)) (rest : Fin q → Fin (2 ^ m)) : Prop :=
        ∃ i : Fin q, let w := ((evalDisc m p rest (next (discAnswer m p k z))).1 i).1
          check w ∧ IsFuzzyAt m p ε w (rest i)
      have hpt (k : Fin (2 ^ m)) (rest : Fin q → Fin (2 ^ m)) :
          (if E (Fin.cons k rest) then (1 : ℝ) else 0) ≤
            (if check z ∧ IsFuzzyAt m p ε z k then (1 : ℝ) else 0) +
            (if Erest k rest then (1 : ℝ) else 0) := by
        by_cases hE : E (Fin.cons k rest)
        · rw [ite_eq_left hE]
          obtain ⟨i, hi⟩ := hE
          refine Fin.cases ?_ ?_ i hi
          · intro h0
            simp only [evalDisc, evalTreeDet, Fin.cons_zero] at h0
            rw [ite_eq_left h0]
            split <;> norm_num
          · intro j hj
            have hr : Erest k rest := ⟨j, by simpa [evalDisc, evalTreeDet] using hj⟩
            rw [ite_eq_left hr]
            split <;> norm_num
        · rw [ite_eq_right hE]; split <;> split <;> norm_num
      have hsum : (eventCount (Fin (q + 1) → Fin (2 ^ m)) E : ℝ) ≤
          (eventCount (Fin (2 ^ m)) (fun k => |p z - thresh m k| ≤ 3 * ε) : ℝ) * ((2 : ℝ) ^ m) ^ q +
          ∑ k : Fin (2 ^ m), (eventCount (Fin q → Fin (2 ^ m)) (Erest k) : ℝ) := by
        rw [hcnt]
        calc
          _ ≤ ∑ k : Fin (2 ^ m), ∑ rest : Fin q → Fin (2 ^ m),
                ((if check z ∧ IsFuzzyAt m p ε z k then (1 : ℝ) else 0) +
                 (if Erest k rest then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun rest _ => hpt k rest
          _ = (∑ k : Fin (2 ^ m), if check z ∧ IsFuzzyAt m p ε z k then (1 : ℝ) else 0) * ((2 : ℝ) ^ m) ^ q +
              ∑ k : Fin (2 ^ m), (eventCount (Fin q → Fin (2 ^ m)) (Erest k) : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Finset.sum_mul,
              Nat.cast_pow, Nat.cast_ofNat, eventCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
              Nat.cast_one, Nat.cast_zero]
            ring_nf
          _ ≤ _ := by
            refine add_le_add ?_ le_rfl
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simp only [eventCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
              Nat.cast_zero]
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases h1 : check z ∧ IsFuzzyAt m p ε z k
            · rw [ite_eq_left h1, ite_eq_left (show |p z - thresh m k| ≤ 3 * ε from h1.2)]
            · rw [ite_eq_right h1]; split <;> norm_num
      have hfirst := fuzzy_single_count m (p z) ε hε
      have hih (k : Fin (2 ^ m)) :
          (eventCount (Fin q → Fin (2 ^ m)) (Erest k) : ℝ) ≤
            (q : ℝ) * (6 * ε + 2 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m) ^ q :=
        (div_le_iff₀ (by positivity)).mp (fuzzy_tree_bound m p hε check (next (discAnswer m p k z)))
      rw [div_le_iff₀ (by positivity)]
      refine hsum.trans ?_
      have hsec : (∑ k : Fin (2 ^ m), (eventCount (Fin q → Fin (2 ^ m)) (Erest k) : ℝ)) ≤
          (2 : ℝ) ^ m * ((q : ℝ) * (6 * ε + 2 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m) ^ q) :=
        (Finset.sum_le_sum fun k _ => hih k).trans_eq (by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hfm : (eventCount (Fin (2 ^ m)) (fun k => |p z - thresh m k| ≤ 3 * ε) : ℝ) * ((2 : ℝ) ^ m) ^ q ≤
          (6 * ε + 2 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ q :=
        mul_le_mul_of_nonneg_right hfirst (by positivity)
      rw [Nat.cast_add, Nat.cast_one, pow_succ']
      linarith

end DiscreteThreshold

section CertificationAlgebra

theorem threshold_gap_ineq {ε T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    T - T / (1 + ε) ^ 2 ≤ 3 * ε := by
  have hd : 0 < (1 + ε) ^ 2 := by positivity
  have _hT0 := hT0
  have h1 : (T - 3 * ε) * (1 + ε) ^ 2 ≤ T := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have h3 : 0 ≤ ε ^ 3 := by positivity
    nlinarith
  have h2 : T - 3 * ε ≤ T / (1 + ε) ^ 2 := (le_div_iff₀ hd).mpr h1
  linarith

/-- Real-valued first-error soundness algebra (§B.3.4). -/
theorem first_error_soundness {N N₁ U : Nat} {ε T p : ℝ}
    (hN : 0 < N) (hN₁ : N₁ ≤ N) (hp : p = (N₁ : ℝ) / (N : ℝ))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hfar : 3 * ε < |p - T|) (b_true b_claim : Bool)
    (hb : b_true = @decide (T < p) (Classical.propDecidable _))
    (hne : b_claim ≠ b_true) :
    (1 + ε) * (U : ℝ) < (N : ℝ) ∨
      (1 + ε) * (if b_claim then (N₁ : ℝ) else ((N - N₁ : Nat) : ℝ)) <
        (if b_claim then T else 1 - T) * (U : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1ε : 0 < 1 + ε := by linarith
  by_cases hup : (1 + ε) * (U : ℝ) < (N : ℝ)
  · exact Or.inl hup
  right
  have hU : (N : ℝ) ≤ (1 + ε) * (U : ℝ) := le_of_not_gt hup
  have hU' : (N : ℝ) / (1 + ε) ≤ (U : ℝ) := (div_le_iff₀ h1ε).mpr (by linarith)
  have hcore : ∀ {c S : ℝ}, 0 ≤ c → c ≤ 1 → S = c * (N : ℝ) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 3 * ε < t - c →
      (1 + ε) * S < t * (U : ℝ) := by
    intro c S _ _ hS t ht0 ht1 hgap
    have hti := threshold_gap_ineq hε0 hε1 ht0 ht1
    have hlt1 : c < t / (1 + ε) ^ 2 := by linarith
    have hlt2 : S < t / (1 + ε) ^ 2 * (N : ℝ) := by rw [hS]; exact mul_lt_mul_of_pos_right hlt1 hNR
    have hle3 : t / (1 + ε) ^ 2 * (N : ℝ) ≤ t * (U : ℝ) / (1 + ε) := by
      have : t / (1 + ε) ^ 2 * (N : ℝ) = (t / (1 + ε)) * ((N : ℝ) / (1 + ε)) := by
        field_simp [h1ε.ne']
      rw [this, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hU' (by positivity)
    exact (lt_div_iff₀ h1ε).mp (hlt2.trans_le hle3) |> fun h => by linarith
  cases bt : b_true <;> cases bc : b_claim
  · simp [bt, bc] at hne
  · simp only [↓reduceIte]
    have hle : ¬ (T < p) := by
      rw [bt] at hb; exact (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mp hb.symm
    have hgap : 3 * ε < T - p := by rwa [abs_of_nonpos (by linarith), neg_sub] at hfar
    have hN1 : (N₁ : ℝ) = p * (N : ℝ) := by rw [hp, div_mul_cancel₀ _ hNR.ne']
    have hp0 : 0 ≤ p := by rw [hp]; positivity
    have hp1 : p ≤ 1 := by rw [hp, div_le_one hNR]; exact_mod_cast hN₁
    exact hcore hp0 hp1 hN1 hT0 hT1 hgap
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : T < p := by
      rw [bt] at hb; exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hb.symm
    have hgap : 3 * ε < (1 - T) - (1 - p) := by rw [abs_of_pos (by linarith)] at hfar; linarith
    have hN0 : ((N - N₁ : Nat) : ℝ) = (1 - p) * (N : ℝ) := by
      rw [Nat.cast_sub hN₁, hp]; field_simp [hNR.ne']
    have hp0 : 0 ≤ 1 - p := by rw [hp, sub_nonneg, div_le_one hNR]; exact_mod_cast hN₁
    have hp1 : 1 - p ≤ 1 := by rw [hp]; linarith [show (0 : ℝ) ≤ (N₁ : ℝ) / N by positivity]
    exact hcore hp0 hp1 hN0 (by linarith) (by linarith) hgap
  · simp [bt, bc] at hne

theorem reqLower_ge_real (m : Nat) (kT : Fin (2 ^ m)) (U : Nat) (b : Bool) :
    (if b then thresh m kT else 1 - thresh m kT) * (U : ℝ) ≤ (reqLower m kT.val U b : ℝ) := by
  have hposN : 0 < 2 ^ m := Nat.two_pow_pos m
  have hposR : (0 : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hposN
  let num : Nat := if b then kT.val else 2 ^ m - kT.val
  have hnum : (if b then thresh m kT else 1 - thresh m kT) = (num : ℝ) / (2 : ℝ) ^ m := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, thresh, num, Nat.cast_sub kT.isLt.le,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    · simp [thresh, num]
  rw [hnum, div_mul_eq_mul_div, div_le_iff₀ hposR]
  have hnat : num * U ≤ reqLower m kT.val U b * 2 ^ m := by
    unfold reqLower
    change num * U ≤ (num * U + (2 ^ m - 1)) / 2 ^ m * 2 ^ m
    have hdm := Nat.div_add_mod (num * U + (2 ^ m - 1)) (2 ^ m)
    have hml := Nat.mod_lt (num * U + (2 ^ m - 1)) hposN
    rw [Nat.mul_comm _ (2 ^ m)]
    omega
  exact_mod_cast hnat

/-- Pure-`Nat` first-error soundness (with `ε = 1 / εDen`, `4 ≤ εDen`, and ceiling threshold
`reqLower`). -/
theorem first_error_soundness_nat {N N₁ U m εDen : Nat} {kT : Fin (2 ^ m)}
    (hN : 0 < N) (hN₁ : N₁ ≤ N) (hε : 4 ≤ εDen)
    (hfar : 3 * (1 / (εDen : ℝ)) < |(N₁ : ℝ) / (N : ℝ) - thresh m kT|)
    (b_claim : Bool)
    (hne : b_claim ≠ @decide (thresh m kT < (N₁ : ℝ) / (N : ℝ)) (Classical.propDecidable _)) :
    (εDen + 1) * U < εDen * N ∨
      (0 < reqLower m kT.val U b_claim ∧
        (εDen + 1) * (if b_claim then N₁ else N - N₁) < εDen * reqLower m kT.val U b_claim) := by
  have hεpos : (0 : ℝ) < εDen := by exact_mod_cast (show 0 < εDen by omega)
  have hε1 : (1 : ℝ) / εDen ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hε)
  rcases first_error_soundness (U := U) hN hN₁ rfl (by positivity) hε1
      (thresh_nonneg m kT) (thresh_le_one m kT) hfar _ b_claim rfl hne with hup | hlo
  · left
    have h1 : ((εDen : ℝ) + 1) * (U : ℝ) < (εDen : ℝ) * (N : ℝ) := by
      have := mul_lt_mul_of_pos_left hup hεpos
      have heq : (εDen : ℝ) * ((1 + 1 / (εDen : ℝ)) * (U : ℝ)) = ((εDen : ℝ) + 1) * (U : ℝ) := by
        field_simp
      linarith
    exact_mod_cast h1
  · right
    have hreq := reqLower_ge_real m kT U b_claim
    have hlt := hlo.trans_le hreq
    have hmul := mul_lt_mul_of_pos_left hlt hεpos
    let nb : Nat := if b_claim then N₁ else N - N₁
    have hnb : (nb : ℝ) = if b_claim then (N₁ : ℝ) else ((N - N₁ : Nat) : ℝ) := by
      cases b_claim <;> simp [nb]
    have h1 : ((εDen : ℝ) + 1) * (nb : ℝ) < (εDen : ℝ) * (reqLower m kT.val U b_claim : ℝ) := by
      rw [hnb]
      have heq : (εDen : ℝ) * ((1 + 1 / (εDen : ℝ)) * (if b_claim then (N₁ : ℝ) else ((N - N₁ : Nat) : ℝ))) =
          ((εDen : ℝ) + 1) * (if b_claim then (N₁ : ℝ) else ((N - N₁ : Nat) : ℝ)) := by field_simp
      linarith
    have hnat : (εDen + 1) * nb < εDen * reqLower m kT.val U b_claim := by exact_mod_cast h1
    refine ⟨?_, hnat⟩
    by_contra hz
    have h0 : reqLower m kT.val U b_claim = 0 := by omega
    rw [h0, Nat.mul_zero] at hnat
    exact Nat.not_lt_zero _ hnat

/-- Honest completeness algebra (§B.3.3): choosing `U = N`, the ceiling lower bound
holds for `b_true = decide (T < N₁ / N)`, including the boundary `T = N₁ / N`. -/
theorem honest_completeness_nat {N N₁ m : Nat} {kT : Fin (2 ^ m)}
    (hN : 0 < N) (_hN₁ : N₁ ≤ N) :
    let b_true := @decide (thresh m kT < (N₁ : ℝ) / (N : ℝ)) (Classical.propDecidable _)
    reqLower m kT.val N b_true ≤ if b_true then N₁ else N - N₁ := by
  have hposN : 0 < 2 ^ m := Nat.two_pow_pos m
  have hposR : (0 : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hposN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  dsimp only
  by_cases h : thresh m kT < (N₁ : ℝ) / (N : ℝ)
  · rw [@decide_eq_true _ (Classical.propDecidable _) h]
    simp only [↓reduceIte, reqLower]
    rw [thresh, div_lt_div_iff₀ hposR hNR] at h
    have hnat : kT.val * N < N₁ * 2 ^ m := by exact_mod_cast h
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_succ, Nat.mul_comm (2 ^ m) N₁]; omega))
  · rw [@decide_eq_false _ (Classical.propDecidable _) h]
    simp only [Bool.false_eq_true, ↓reduceIte, reqLower]
    rw [thresh, div_lt_div_iff₀ hposR hNR, not_lt] at h
    have hnat : N₁ * 2 ^ m ≤ kT.val * N := by exact_mod_cast h
    have hsub : (2 ^ m - kT.val) * N ≤ (N - N₁) * 2 ^ m := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm (2 ^ m) N]
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_succ, Nat.mul_comm (2 ^ m) (N - N₁)]; omega))

theorem reqLower_le_U (m : Nat) (kT : Fin (2 ^ m)) (U : Nat) (b : Bool) :
    reqLower m kT.val U b ≤ U := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  unfold reqLower
  have hnum : (if b then kT.val else 2 ^ m - kT.val) ≤ 2 ^ m := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.sub_le _ _
    · simp only [↓reduceIte]; exact kT.isLt.le
  have hmul : (if b then kT.val else 2 ^ m - kT.val) * U ≤ U * 2 ^ m :=
    (Nat.mul_le_mul_right U hnum).trans_eq (Nat.mul_comm _ _)
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_succ, Nat.mul_comm (2 ^ m) U]; omega))

/-- Least differing coordinate between two distinct Boolean transcripts. -/
theorem first_error_index {q : Nat} {canon claim : Fin q → Bool} (hne : claim ≠ canon) :
    ∃ i₀ : Fin q, claim i₀ ≠ canon i₀ ∧ ∀ j : Fin q, j.val < i₀.val → claim j = canon j := by
  classical
  have hex : ∃ n : Nat, ∃ h : n < q, claim ⟨n, h⟩ ≠ canon ⟨n, h⟩ := by
    by_contra hall
    apply hne
    funext i
    by_contra hdi
    exact hall ⟨i.val, i.isLt, hdi⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀, hdiff⟩ := Nat.find_spec hex
  refine ⟨⟨n₀, hn₀⟩, hdiff, fun j hj => ?_⟩
  by_contra hdj
  exact Nat.find_min hex hj ⟨j.isLt, hdj⟩

/-- On an adaptive query tree, if `claim` agrees with `canon` before `i₀`, then
the `i₀`-th query issued along `replayTree claim T` equals the `i₀`-th query of `canon`. -/
theorem replayTree_query_eq_of_prefix {Query Outcome : Type} :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (oracle : Fin q → Query → Bool)
      (claim : Fin q → Bool) (i₀ : Fin q),
      (∀ j : Fin q, j.val < i₀.val → claim j = ((evalTreeDet oracle T).1 j).2) →
      ((replayTree claim T).1 i₀).1 = ((evalTreeDet oracle T).1 i₀).1
  | 0, _, _, _, i₀, _ => i₀.elim0
  | q + 1, .query z next, oracle, claim, i₀, hpref => by
      refine Fin.cases ?_ ?_ i₀ hpref
      · intro _; simp [replayTree, evalTreeDet]
      · intro j hj
        have h0 : claim 0 = oracle 0 z := by
          simpa [evalTreeDet] using hj 0 (Nat.succ_pos j.val)
        simp only [replayTree, evalTreeDet, Fin.cons_succ, h0]
        exact replayTree_query_eq_of_prefix (next (oracle 0 z)) (fun i => oracle i.succ)
          (fun i => claim i.succ) j fun k hk => by
            simpa [evalTreeDet] using hj k.succ (Nat.succ_lt_succ hk)

theorem replayTree_eq_of_eq_replies {Query Outcome : Type} :
    ∀ {q : Nat} (T : AdaptiveTree Query Outcome q) (oracle : Fin q → Query → Bool)
      (claim : Fin q → Bool),
      (∀ j : Fin q, claim j = ((evalTreeDet oracle T).1 j).2) →
      replayTree claim T = evalTreeDet oracle T
  | 0, .leaf out, _, _, _ => by simp [replayTree, evalTreeDet]
  | q + 1, .query z next, oracle, claim, hall => by
      have h0 : claim 0 = oracle 0 z := by simpa [evalTreeDet] using hall 0
      simp only [replayTree, evalTreeDet, h0]
      have hrest := replayTree_eq_of_eq_replies (next (oracle 0 z)) (fun i => oracle i.succ)
        (fun i => claim i.succ) fun k => by simpa [evalTreeDet] using hall k.succ
      simp only [replayTree] at hrest
      rw [hrest]

/-- First-error budget arithmetic (§B.3.5): combines discrete coupling, fuzzy-zone bound,
and inner verification error budget `η` into both the outer-bad probability and unified
expected error bound `e_R + h_x + 6 q ε + 4 q Δ + η`. -/
theorem localCert_budget_combine {e_R h_x ε Δ η : ℝ} {q : Nat}
    (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) :
    e_R + h_x + (q : ℝ) * Δ + η ≤
      e_R + h_x + 6 * (q : ℝ) * ε + 4 * (q : ℝ) * Δ + η ∧
    e_R + h_x + (q : ℝ) * Δ + (q : ℝ) * (6 * ε + 2 * Δ) + η ≤
      e_R + h_x + 6 * (q : ℝ) * ε + 4 * (q : ℝ) * Δ + η := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : 0 ≤ (q : ℝ) * ε := mul_nonneg hq hε
  have h2 : 0 ≤ (q : ℝ) * Δ := mul_nonneg hq hΔ
  constructor <;> linarith

/-- Discrete threshold coupling TV bound `TV(T^p, T^{A_m}) ≤ q / 2^m` (§B.3.1). -/
theorem disc_coupling_tv {Ω Query Outcome : Type} [Fintype Ω] [Fintype Query] [Fintype Outcome]
    [DecidableEq Query] [DecidableEq Outcome] (m : Nat) {p : Query → ℝ} (hp : ValidProb p)
    {q : Nat} (hq : 0 < q) (T : Ω → AdaptiveTree Query Outcome q) :
    tv (avgTranscriptProb p T) (avgTranscriptProb (discProb m p) T) ≤ (q : ℝ) / (2 : ℝ) ^ m := by
  by_cases hΩ : Fintype.card Ω = 0
  · simp only [tv, avgTranscriptProb, hΩ, Nat.cast_zero, div_zero, sub_self, abs_zero,
      Finset.sum_const_zero, mul_zero]; positivity
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΩ
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine (avg_tv_transcript_le hp (discProb_valid m p) hq T).trans ?_
  have hocc_nn (z : Query) : 0 ≤ avgOccupancy p T z :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      div_nonneg (Finset.sum_nonneg fun ω _ => stepMarginal_nonneg hp (T ω) i z) hc.le)
  have hocc_one : (∑ z : Query, avgOccupancy p T z) = 1 := by
    unfold avgOccupancy avgStepMarginal
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hi (i : Fin q) : ∑ z : Query, (∑ ω : Ω, stepMarginal p (T ω) i z) / (Fintype.card Ω : ℝ) = 1 := by
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [stepMarginal_sum_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        div_self hc.ne']
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  calc
    (q : ℝ) * ∑ z : Query, avgOccupancy p T z * |p z - discProb m p z|
        ≤ (q : ℝ) * ∑ z : Query, avgOccupancy p T z * (1 / (2 : ℝ) ^ m) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (Nat.cast_nonneg _)
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (discProb_approx m p z (hp z).1 (hp z).2) (hocc_nn z)
    _ = (q : ℝ) / (2 : ℝ) ^ m := by rw [← Finset.sum_mul, hocc_one, one_mul, mul_one_div]

theorem execEventProb_union_le {Query Outcome : Type} {p : Query → ℝ} (hp : ValidProb p)
    {q : Nat} (T : AdaptiveTree Query Outcome q) (E₁ E₂ : QueryTranscript Query Outcome q → Prop) :
    execEventProb p T (fun ty => E₁ ty ∨ E₂ ty) ≤ execEventProb p T E₁ + execEventProb p T E₂ := by
  classical
  unfold execEventProb
  rw [← execExpect_add]
  refine execExpect_mono hp T fun ty => ?_
  by_cases h1 : E₁ ty <;> by_cases h2 : E₂ ty <;> simp [h1, h2]

theorem disc_bad_event_bound {Ω Query Outcome : Type} [Fintype Ω] (m : Nat)
    {p : Query → ℝ} (hp : ValidProb p) {q : Nat} (T : Ω → AdaptiveTree Query Outcome q)
    (target : Outcome) (bad : Query → Prop) (e_R h_x : ℝ)
    (he : avgExecExpect p T (fun _ ty => @ite ℝ (ty.2 ≠ target) (Classical.propDecidable _) 1 0) ≤ e_R)
    (hh : avgExecExpect p T (fun _ ty => @ite ℝ (∃ i : Fin q, bad (ty.1 i).1) (Classical.propDecidable _) 1 0) ≤ h_x) :
    (eventCount (Ω × (Fin q → Fin (2 ^ m))) (fun a =>
      let tr := evalDisc m p a.2 (T a.1)
      tr.2 ≠ target ∨ ∃ i : Fin q, bad (tr.1 i).1) : ℝ) /
      ((Fintype.card Ω : ℝ) * ((2 : ℝ) ^ m) ^ q) ≤ e_R + h_x + (q : ℝ) / (2 : ℝ) ^ m := by
  classical
  by_cases hΩ : Fintype.card Ω = 0
  · simp only [hΩ, Nat.cast_zero, zero_mul, div_zero]
    have he0 : 0 ≤ e_R := by simp [avgExecExpect, hΩ] at he; exact he
    have hh0 : 0 ≤ h_x := by simp [avgExecExpect, hΩ] at hh; exact hh
    positivity
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΩ
  have h2 : 0 < ((2 : ℝ) ^ m) ^ q := by positivity
  let E (ty : QueryTranscript Query Outcome q) : Prop := ty.2 ≠ target ∨ ∃ i : Fin q, bad (ty.1 i).1
  have hsplit : (eventCount (Ω × (Fin q → Fin (2 ^ m))) (fun a => E (evalDisc m p a.2 (T a.1))) : ℝ) /
      ((Fintype.card Ω : ℝ) * ((2 : ℝ) ^ m) ^ q) =
      (∑ ω : Ω, (eventCount (Fin q → Fin (2 ^ m)) (fun ks => E (evalDisc m p ks (T ω))) : ℝ) /
        ((2 : ℝ) ^ m) ^ q) / (Fintype.card Ω : ℝ) := by
    rw [← Finset.sum_div, div_div, mul_comm (Fintype.card Ω : ℝ)]
    congr 1
    simp only [eventCount, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  rw [hsplit]
  have hper (ω : Ω) : (eventCount (Fin q → Fin (2 ^ m)) (fun ks => E (evalDisc m p ks (T ω))) : ℝ) /
      ((2 : ℝ) ^ m) ^ q ≤ execEventProb p (T ω) (fun ty => ty.2 ≠ target) +
        execEventProb p (T ω) (fun ty => ∃ i : Fin q, bad (ty.1 i).1) + (q : ℝ) / (2 : ℝ) ^ m := by
    have h1 := (abs_sub_le_iff.mp (disc_event_diff_le m hp (T ω) E)).1
    have h2' := execEventProb_union_le hp (T ω) (fun ty => ty.2 ≠ target) (fun ty => ∃ i, bad (ty.1 i).1)
    linarith
  calc
    _ ≤ (∑ ω : Ω, (execEventProb p (T ω) (fun ty => ty.2 ≠ target) +
          execEventProb p (T ω) (fun ty => ∃ i : Fin q, bad (ty.1 i).1) + (q : ℝ) / (2 : ℝ) ^ m)) /
        (Fintype.card Ω : ℝ) := div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hper ω) hc.le
    _ = avgExecExpect p T (fun _ ty => @ite ℝ (ty.2 ≠ target) (Classical.propDecidable _) 1 0) +
        avgExecExpect p T (fun _ ty => @ite ℝ (∃ i : Fin q, bad (ty.1 i).1) (Classical.propDecidable _) 1 0) +
        (q : ℝ) / (2 : ℝ) ^ m := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            add_div, avgExecExpect, execEventProb, mul_div_cancel_left₀ _ hc.ne']
    _ ≤ _ := by linarith

end CertificationAlgebra

end NPOracle.LocalCert
