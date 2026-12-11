import Theoretical.Games.FixedTopologyMIP
import Theoretical.Games.GameComplexityG3Compile
import Theoretical.Games.GameComplexityG2
import Theoretical.Games.GameComplexityG1

/-! Proofs for G5: projection closure of `ACC ∘ THR` circuits (preserving exact
depth and gate count), fixed-topology projection reductions from `MIP(2,1)` to
polynomial-factor gap problems for `A(G, g)` and `μ(F, g)` (and last-bit), and
Williams-style `qp-ACC ∘ THR` lower bounds for gap separators and binary
numerical estimators (§16, G.6). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding _root_.NPOracle.ActualRankEncoding RawSATBatch SATQueryCertificate
open Polynomial NondeterministicTime

/-! ### 1. Projection closure of `ThresholdGate` and `LayeredACCCircuit` -/

/-- Substitute a projection `π : Projection n k` into an integer threshold gate `g`. -/
def ThresholdGate.compProjection {n k : Nat} (g : ThresholdGate k) (π : Projection n k) :
    ThresholdGate n where
  weights i :=
    ((List.finRange k).map fun j =>
      match π j with
      | .const _ => 0
      | .pos i' => if i' = i then g.weights j else 0
      | .neg i' => if i' = i then -g.weights j else 0).sum
  threshold :=
    g.threshold -
      ((List.finRange k).map fun j =>
        match π j with
        | .const true => g.weights j
        | .neg _ => g.weights j
        | _ => 0).sum

private theorem sum_finRange_eq {α : Type} [AddCommMonoid α] {n : Nat} (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem thresholdGate_comp_projection_eval {n k : Nat} (g : ThresholdGate k)
    (π : Projection n k) (x : Transcript n) :
    (g.compProjection π).eval x = g.eval (π.eval x) := by
  let coeff (j : Fin k) (i : Fin n) : Int :=
    match π j with
    | .const _ => 0
    | .pos i' => if i' = i then g.weights j else 0
    | .neg i' => if i' = i then -g.weights j else 0
  let bias (j : Fin k) : Int :=
    match π j with
    | .const true => g.weights j
    | .neg _ => g.weights j
    | _ => 0
  have hterm : ∀ j : Fin k,
      (if (π j).eval x then g.weights j else 0) =
        (∑ i : Fin n, if x i then coeff j i else 0) + bias j := by
    intro j
    cases hp : π j with
    | const b => cases b <;> simp [ProjectionAtom.eval, coeff, bias, hp]
    | pos i' =>
      have hsum : (∑ i : Fin n, if x i then (if i' = i then g.weights j else 0) else 0) =
          if x i' then g.weights j else 0 := by
        rw [Finset.sum_eq_single i']
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [ProjectionAtom.eval, coeff, bias, hp, add_zero]; exact hsum.symm
    | neg i' =>
      have hsum : (∑ i : Fin n, if x i then (if i' = i then -g.weights j else 0) else 0) =
          if x i' then -g.weights j else 0 := by
        rw [Finset.sum_eq_single i']
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [ProjectionAtom.eval, coeff, bias, hp, hsum]
      rcases Bool.eq_false_or_eq_true (x i') with hxi | hxi <;> simp [hxi]
  have hws : g.weightedSum (π.eval x) =
      (g.compProjection π).weightedSum x + ∑ j : Fin k, bias j := by
    unfold ThresholdGate.weightedSum ThresholdGate.compProjection Projection.eval
    simp only [sum_finRange_eq]
    calc (∑ j : Fin k, if (π j).eval x then g.weights j else 0)
        = ∑ j : Fin k, ((∑ i : Fin n, if x i then coeff j i else 0) + bias j) :=
            Finset.sum_congr rfl fun j _ => hterm j
      _ = (∑ j : Fin k, ∑ i : Fin n, if x i then coeff j i else 0) + ∑ j : Fin k, bias j :=
            Finset.sum_add_distrib
      _ = (∑ i : Fin n, ∑ j : Fin k, if x i then coeff j i else 0) + ∑ j : Fin k, bias j := by
            rw [Finset.sum_comm]
      _ = (∑ i : Fin n, if x i then ∑ j : Fin k, coeff j i else 0) + ∑ j : Fin k, bias j := by
            congr 1; apply Finset.sum_congr rfl; intro i _; cases x i <;> simp
  unfold ThresholdGate.eval
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, hws, ThresholdGate.compProjection, sum_finRange_eq]
  change g.threshold - ∑ j : Fin k, bias j ≤ _ ↔ _
  omega

/-- Compose an `ACC ∘ THR` circuit with a projection, keeping identical depth and size. -/
def LayeredACCCircuit.compProjection {m n k d : Nat} (C : LayeredACCCircuit m k d)
    (π : Projection n k) : LayeredACCCircuit m n d where
  thrWidth := C.thrWidth
  thr j := (C.thr j).compProjection π
  layers := C.layers

theorem accThr_comp_projection {m n k d : Nat} (C : LayeredACCCircuit m k d)
    (π : Projection n k) :
    (C.compProjection π).size = C.size ∧
    ∀ x : Transcript n, (C.compProjection π).eval x = C.eval (π.eval x) := by
  refine ⟨rfl, fun x => ?_⟩
  unfold LayeredACCCircuit.eval LayeredACCCircuit.compProjection
  congr 1; funext j; exact thresholdGate_comp_projection_eval (C.thr j) π x

/-! ### 2. Depth padding, DNF for finite input lengths, and `QuasiPoly` closure -/

def ACCLayers.padOne {m : Nat} : {w d : Nat} → ACCLayers m w d → ACCLayers m w (d + 1)
  | _w, 0, .out wire => .cons (fun _ : Fin 1 => ⟨.and, 1, fun _ => wire⟩) (.out ⟨0, Nat.zero_lt_one⟩)
  | _, _ + 1, .cons gates rest => .cons gates rest.padOne

theorem ACCLayers.padOne_spec {m : Nat} : {w d : Nat} → (L : ACCLayers m w d) →
    L.padOne.size = L.size + 1 ∧ ∀ v, L.padOne.eval v = L.eval v
  | _, 0, .out _ => ⟨rfl, fun _ => by simp [padOne, eval, ACCGate.eval, List.finRange_succ]⟩
  | _, _ + 1, .cons _ rest => by
    obtain ⟨hs, he⟩ := rest.padOne_spec
    exact ⟨by simp [padOne, size, hs, Nat.add_assoc], fun v => by simp [padOne, eval, he]⟩

def ACCLayers.padAdd {m w d : Nat} (L : ACCLayers m w d) : (e : Nat) → ACCLayers m w (d + e)
  | 0 => L
  | e + 1 => (L.padAdd e).padOne

theorem ACCLayers.padAdd_spec {m w d : Nat} (L : ACCLayers m w d) (e : Nat) :
    (L.padAdd e).size = L.size + e ∧ ∀ v, (L.padAdd e).eval v = L.eval v := by
  induction e with
  | zero => exact ⟨by simp [padAdd], fun _ => rfl⟩
  | succ e ih =>
    obtain ⟨hs, he⟩ := (L.padAdd e).padOne_spec
    exact ⟨by simp [padAdd, hs, ih.1, Nat.add_assoc], fun v => by simp [padAdd, he, ih.2]⟩

def LayeredACCCircuit.padTo {m n d : Nat} (C : LayeredACCCircuit m n d) (d' : Nat) (h : d ≤ d') :
    LayeredACCCircuit m n d' where
  thrWidth := C.thrWidth
  thr := C.thr
  layers := cast (by congr 1; omega) (C.layers.padAdd (d' - d))

theorem LayeredACCCircuit.padTo_spec {m n d : Nat} (C : LayeredACCCircuit m n d) (d' : Nat) (h : d ≤ d') :
    (C.padTo d' h).size = C.size + (d' - d) ∧ ∀ x, (C.padTo d' h).eval x = C.eval x := by
  have heq : d + (d' - d) = d' := by omega
  obtain ⟨hs, he⟩ := C.layers.padAdd_spec (d' - d)
  have hcast : ∀ (d1 d2 : Nat) (e : d1 = d2) (L : ACCLayers m C.thrWidth d1),
      (cast (congrArg (ACCLayers m C.thrWidth) e) L).size = L.size ∧
      ∀ v, (cast (congrArg (ACCLayers m C.thrWidth) e) L).eval v = L.eval v := by
    intro d1 d2 e L; subst e; exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨cs, ce⟩ := hcast _ _ heq (C.layers.padAdd (d' - d))
  exact ⟨by unfold padTo size; dsimp only; rw [cs, hs]; omega, fun x => by unfold padTo eval; dsimp only; rw [ce, he]⟩

/-- Depth-2 DNF `ACC[m] ∘ THR` circuit computing any fixed Boolean function on `n` bits. -/
def LayeredACCCircuit.dnf (m n : Nat) (f : Transcript n → Bool) : LayeredACCCircuit m n 2 where
  thrWidth := 2 * n
  thr t :=
    if t.val < n then
      ⟨fun i => if i.val = t.val then 1 else 0, 1⟩
    else
      ⟨fun i => if i.val = t.val - n then -1 else 0, 0⟩
  layers :=
    .cons (fun a : Fin (2 ^ n) =>
      let v := binaryTranscript n a.val
      if f v then
        ⟨.and, n, fun i => if v i then ⟨i.val, by omega⟩ else ⟨n + i.val, by omega⟩⟩
      else
        ⟨.or, 0, fun i => i.elim0⟩)
      (.cons (fun _ : Fin 1 => ⟨.or, 2 ^ n, fun a => a⟩) (.out ⟨0, Nat.zero_lt_one⟩))

theorem LayeredACCCircuit.dnf_spec (m n : Nat) (f : Transcript n → Bool) :
    (LayeredACCCircuit.dnf m n f).size = 2 * n + 2 ^ n + 2 ∧
    ∀ x : Transcript n, (LayeredACCCircuit.dnf m n f).eval x = f x := by
  refine ⟨by simp [dnf, size, ACCLayers.size]; omega, fun x => ?_⟩
  let thr : Fin (2 * n) → Bool := fun t => ((dnf m n f).thr t).eval x
  have hpos : ∀ i : Fin n, thr ⟨i.val, by omega⟩ = x i := by
    intro i; simp only [thr, dnf, i.isLt, ↓reduceIte, ThresholdGate.eval, ThresholdGate.weightedSum, sum_finRange_eq]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; cases hxi : x i <;> decide
    · intro j _ hne; have : j.val ≠ i.val := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hneg : ∀ i : Fin n, thr ⟨n + i.val, by omega⟩ = !x i := by
    intro i
    simp only [thr, dnf, show ¬ n + i.val < n by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      ThresholdGate.eval, ThresholdGate.weightedSum, sum_finRange_eq]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; cases hxi : x i <;> decide
    · intro j _ hne; have : j.val ≠ i.val := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let mkGate (v : Transcript n) : ACCGate m (2 * n) :=
    if f v then
      ⟨.and, n, fun i => if v i then ⟨i.val, by omega⟩ else ⟨n + i.val, by omega⟩⟩
    else ⟨.or, 0, fun i => i.elim0⟩
  have hmk : ∀ v : Transcript n, (mkGate v).eval thr = true ↔ f v = true ∧ v = x := by
    intro v
    cases hfv : f v with
    | false =>
      have : mkGate v = ⟨.or, 0, fun i => i.elim0⟩ := by simp [mkGate, hfv]
      rw [this]; simp [ACCGate.eval]
    | true =>
      have : mkGate v = ⟨.and, n, fun i => if v i then ⟨i.val, by omega⟩ else ⟨n + i.val, by omega⟩⟩ := by
        simp [mkGate, hfv]
      rw [this]
      simp only [ACCGate.eval, List.all_eq_true, List.mem_finRange, true_imp_iff, true_and]
      constructor
      · intro hall; funext i; have hi := hall i
        cases hb : v i with
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hneg] at hi
          cases hx : x i <;> simp [hx] at hi ⊢
        | true =>
          simp only [hb, ↓reduceIte, hpos] at hi; exact hi.symm
      · rintro rfl i
        cases hb : v i with
        | false => simp [hb, hneg]
        | true => simp [hb, hpos]
  apply Bool.eq_iff_iff.mpr
  change ((List.finRange (2 ^ n)).any fun a => (mkGate (binaryTranscript n a.val)).eval thr) = true ↔ f x = true
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, _, ha⟩
    obtain ⟨hfv, heq⟩ := (hmk _).mp ha
    rwa [← heq]
  · intro hfx
    exact ⟨⟨binaryValue x, binary_bound x⟩, List.mem_finRange _, (hmk _).mpr ⟨by rwa [encode_binaryValue], encode_binaryValue x⟩⟩

/-- `n + 2 ≤ 2 ^ (log₂ n + 2)` for all `n`. -/
theorem add_two_le_two_pow_log2 (n : Nat) : n + 2 ≤ 2 ^ (Nat.log2 n + 2) := by
  cases n with
  | zero => decide
  | succ n =>
    have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := by
      have := Nat.log2_self_le (Nat.succ_ne_zero n)
      exact (Nat.log2_lt (Nat.succ_ne_zero n)).mp (Nat.lt_succ_self _)
    rw [pow_succ (a := 2) (Nat.log2 (n + 1) + 1)]
    have : 2 ≤ 2 ^ (Nat.log2 (n + 1) + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos (Nat.log2 (n + 1)))
    omega

theorem quasiPoly_comp_poly {f outLen : Nat → Nat} (hf : QuasiPoly f)
    (hp : ∃ p : Polynomial Nat, ∀ n, outLen n ≤ p.eval n) :
    QuasiPoly fun n => f (outLen n) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨p, hpo⟩ := hp
  obtain ⟨d, _, hd⟩ := poly_le_pow_add_two p
  refine ⟨(d + 2) * c, fun n => (hc (outLen n)).trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  have h1 : outLen n ≤ 2 ^ (d * (Nat.log2 n + 2)) :=
    ((hpo n).trans (hd n)).trans ((Nat.pow_le_pow_left (add_two_le_two_pow_log2 n) d).trans
      (by rw [← pow_mul, Nat.mul_comm]))
  have hlog : Nat.log2 (outLen n) ≤ d * (Nat.log2 n + 2) := by
    by_cases hz : outLen n = 0
    · simp [hz]
    · have hlt : 2 ^ Nat.log2 (outLen n) ≤ 2 ^ (d * (Nat.log2 n + 2)) :=
        (Nat.log2_self_le hz).trans h1
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlt
  set L := Nat.log2 n + 2
  have hL : 2 ≤ L := by omega
  have hstep : Nat.log2 (outLen n) + 2 ≤ L ^ (d + 2) := by
    have hpow : d + 1 ≤ L ^ (d + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL (d + 1))
    calc Nat.log2 (outLen n) + 2 ≤ (d + 1) * L := by nlinarith
      _ ≤ L ^ (d + 1) * L := Nat.mul_le_mul_right L hpow
      _ = L ^ (d + 2) := (pow_succ L (d + 1)).symm
  rw [pow_mul]
  exact Nat.pow_le_pow_left hstep c

theorem quasiPoly_add_const {f : Nat → Nat} (hf : QuasiPoly f) (K : Nat) :
    QuasiPoly fun n => f n + K := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨max c (K + 1) + 1, fun n => ?_⟩
  set L := Nat.log2 n + 2
  have hL : 2 ≤ L := by omega
  have h1 : (L ^ c) ≤ L ^ max c (K + 1) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : K ≤ L ^ max c (K + 1) :=
    (Nat.le_succ K).trans ((Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL (K + 1))).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have h3 : 2 ^ L ^ max c (K + 1) + 2 ^ L ^ max c (K + 1) ≤ 2 ^ L ^ (max c (K + 1) + 1) := by
    have : L ^ max c (K + 1) + 1 ≤ L ^ (max c (K + 1) + 1) := by
      rw [pow_succ]; have := Nat.one_le_pow (max c (K + 1)) L (by omega); nlinarith
    calc 2 ^ L ^ max c (K + 1) + 2 ^ L ^ max c (K + 1)
        = 2 ^ (L ^ max c (K + 1) + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ L ^ (max c (K + 1) + 1) := Nat.pow_le_pow_right (by decide) this
  have hf' : f n ≤ 2 ^ L ^ max c (K + 1) := (hc n).trans (Nat.pow_le_pow_right (by decide) h1)
  have hK' : K ≤ 2 ^ L ^ max c (K + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) h2)
  exact (Nat.add_le_add hf' hK').trans h3

theorem quasipoly_accThr_closed_under_projection {L : List Bool → Prop} {P : PromiseProblem}
    (R : ProjectionReduction L P) (hSep : SeparatedByQPACCThr P) : InQPACCThr L := by
  classical
  obtain ⟨m, d, C, hQP, hC⟩ := hSep
  let D := max d 2
  let finMax := 2 * R.cutoff + 2 ^ R.cutoff + 2
  let circ (n : Nat) : LayeredACCCircuit m n D :=
    if h : R.cutoff ≤ n then
      ((C (R.outLen n)).compProjection (R.proj n)).padTo D (le_max_left d 2)
    else
      (LayeredACCCircuit.dnf m n (fun x => decide (L (List.ofFn x)))).padTo D (le_max_right d 2)
  have hQP' := quasiPoly_add_const (quasiPoly_comp_poly hQP R.polyBound) (finMax + D)
  refine ⟨m, D, circ, ?_, fun n x => ?_⟩
  · obtain ⟨c, hc⟩ := hQP'
    refine ⟨c, fun n => ?_⟩
    by_cases h : R.cutoff ≤ n
    · have hs := ((C (R.outLen n)).compProjection (R.proj n)).padTo_spec D (le_max_left d 2)
      have hc' := accThr_comp_projection (C (R.outLen n)) (R.proj n)
      simp only [circ, h, ↓reduceDIte, hs.1, hc'.1]
      exact (show (C (R.outLen n)).size + (D - d) ≤ (C (R.outLen n)).size + (finMax + D) from
        Nat.add_le_add_left ((Nat.sub_le D d).trans (Nat.le_add_left D finMax)) _).trans (hc n)
    · have hs := (LayeredACCCircuit.dnf m n (fun x => decide (L (List.ofFn x)))).padTo_spec D (le_max_right d 2)
      have hd' := LayeredACCCircuit.dnf_spec m n (fun x => decide (L (List.ofFn x)))
      have hpow : 2 ^ n ≤ 2 ^ R.cutoff := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [circ, h, ↓reduceDIte, hs.1, hd'.1]
      exact (show 2 * n + 2 ^ n + 2 + (D - 2) ≤ (C (R.outLen n)).size + (finMax + D) by dsimp [finMax]; omega).trans (hc n)
  · by_cases h : R.cutoff ≤ n
    · have hs := ((C (R.outLen n)).compProjection (R.proj n)).padTo_spec D (le_max_left d 2)
      have hc' := accThr_comp_projection (C (R.outLen n)) (R.proj n)
      simp only [circ, h, ↓reduceDIte, hs.2, hc'.2]
      constructor
      · intro he; by_contra hnl
        exact Bool.noConfusion (he.symm.trans ((hC _ _).2 ((R.correct n x h).2 hnl)))
      · intro hl; exact (hC _ _).1 ((R.correct n x h).1 hl)
    · have hs := (LayeredACCCircuit.dnf m n (fun x => decide (L (List.ofFn x)))).padTo_spec D (le_max_right d 2)
      have hd' := LayeredACCCircuit.dnf_spec m n (fun x => decide (L (List.ofFn x)))
      simp [circ, h, hs.2, hd'.2]

/-! ### 3. Multi-output parallel stacking for binary estimator disjunction -/

private inductive LayerBundle (m : Nat) : (wIn wOut depth : Nat) → Type where
  | id {w : Nat} : LayerBundle m w w 0
  | cons {wIn wMid wOut d : Nat} (gates : Fin wMid → ACCGate m wIn)
      (rest : LayerBundle m wMid wOut d) : LayerBundle m wIn wOut (d + 1)

private def LayerBundle.eval {m : Nat} : {wIn wOut d : Nat} →
    LayerBundle m wIn wOut d → Transcript wIn → Transcript wOut
  | _, _, 0, .id, v => v
  | _, _, _ + 1, .cons gates rest, v => rest.eval (fun j => (gates j).eval v)

private def LayerBundle.size {m : Nat} : {wIn wOut d : Nat} → LayerBundle m wIn wOut d → Nat
  | _, _, 0, .id => 0
  | _, _, _ + 1, @cons _ _ wMid _ _ _ rest => wMid + rest.size

private def LayerBundle.ofLayers {m : Nat} : {w d : Nat} → ACCLayers m w d →
    Σ wOut, LayerBundle m w wOut d × Fin wOut
  | w, 0, .out wire => ⟨w, .id, wire⟩
  | _, _ + 1, .cons gates rest =>
    let ⟨wOut, B, out⟩ := ofLayers rest
    ⟨wOut, .cons gates B, out⟩

private theorem LayerBundle.ofLayers_spec {m : Nat} : {w d : Nat} → (L : ACCLayers m w d) →
    (ofLayers L).2.1.size = L.size ∧ ∀ v, (ofLayers L).2.1.eval v (ofLayers L).2.2 = L.eval v
  | _, 0, .out _ => ⟨rfl, fun _ => rfl⟩
  | _, _ + 1, .cons gates rest => by
    obtain ⟨hs, he⟩ := ofLayers_spec rest
    rcases hr : ofLayers rest with ⟨wOut, B, out⟩
    rw [hr] at hs he
    have heq : ofLayers (.cons gates rest) = ⟨wOut, .cons gates B, out⟩ := by
      simp only [ofLayers]
      exact congrArg (fun p : Σ wOut, LayerBundle m _ wOut _ × Fin wOut =>
        (⟨p.1, (.cons gates p.2.1, p.2.2)⟩ : Σ wOut, LayerBundle m _ wOut _ × Fin wOut)) hr
    rw [heq]; exact ⟨by simp [size, ACCLayers.size, hs], fun v => by simp [eval, ACCLayers.eval, he]⟩

private def ACCGate.shift {m w w' : Nat} (f : Fin w → Fin w') (g : ACCGate m w) : ACCGate m w' :=
  ⟨g.op, g.arity, f ∘ g.wire⟩

private def LayerBundle.par {m : Nat} : {w1 o1 w2 o2 d : Nat} →
    LayerBundle m w1 o1 d → LayerBundle m w2 o2 d → LayerBundle m (w1 + w2) (o1 + o2) d
  | _, _, _, _, 0, .id, .id => .id
  | _, _, _, _, _ + 1, .cons g1 r1, .cons g2 r2 =>
    .cons (Fin.addCases (fun i => (g1 i).shift (Fin.castAdd _)) (fun j => (g2 j).shift (Fin.natAdd _)))
      (par r1 r2)

private theorem LayerBundle.par_spec {m : Nat} : {w1 o1 w2 o2 d : Nat} →
    (B1 : LayerBundle m w1 o1 d) → (B2 : LayerBundle m w2 o2 d) →
    (par B1 B2).size = B1.size + B2.size ∧
    ∀ v : Transcript (w1 + w2),
      (∀ i : Fin o1, (par B1 B2).eval v (i.castAdd o2) = B1.eval (fun t => v (t.castAdd w2)) i) ∧
      (∀ j : Fin o2, (par B1 B2).eval v (j.natAdd o1) = B2.eval (fun t => v (t.natAdd w1)) j)
  | _, _, _, _, 0, .id, .id => ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | w1, _, w2, _, _ + 1, @cons _ _ m1 _ _ g1 r1, @cons _ _ m2 _ _ g2 r2 => by
    obtain ⟨hs, he⟩ := par_spec r1 r2
    have hsh : ∀ {w w' : Nat} (f : Fin w → Fin w') (g : ACCGate m w) (v : Transcript w'),
        (g.shift f).eval v = g.eval (v ∘ f) := fun f g v => by cases g.op <;> rfl
    refine ⟨by simp [par, size, hs]; omega, fun v => ?_⟩
    obtain ⟨h1, h2⟩ := he _
    have hmid1 : (fun t : Fin m1 => Fin.addCases (motive := fun _ => ACCGate m (w1 + w2))
        (fun i => (g1 i).shift (Fin.castAdd w2)) (fun j => (g2 j).shift (Fin.natAdd w1)) (t.castAdd m2) |>.eval v) =
        fun t => (g1 t).eval (fun u => v (u.castAdd w2)) := funext fun t => by simp [hsh]; rfl
    have hmid2 : (fun t : Fin m2 => Fin.addCases (motive := fun _ => ACCGate m (w1 + w2))
        (fun i => (g1 i).shift (Fin.castAdd w2)) (fun j => (g2 j).shift (Fin.natAdd w1)) (t.natAdd m1) |>.eval v) =
        fun t => (g2 t).eval (fun u => v (u.natAdd w1)) := funext fun t => by simp [hsh]; rfl
    exact ⟨fun i => by simp only [par, eval]; rw [h1 i, hmid1], fun j => by simp only [par, eval]; rw [h2 j, hmid2]⟩

private def LayerBundle.appendOr {m : Nat} : {w o d : Nat} →
    LayerBundle m w o d → (k : Nat) → (Fin k → Fin o) → ACCLayers m w (d + 1)
  | _, _, 0, .id, k, wires => .cons (fun _ : Fin 1 => ⟨.or, k, wires⟩) (.out ⟨0, Nat.zero_lt_one⟩)
  | _, _, _ + 1, .cons gates rest, k, wires => .cons gates (rest.appendOr k wires)

private theorem LayerBundle.appendOr_spec {m : Nat} : {w o d : Nat} →
    (B : LayerBundle m w o d) → (k : Nat) → (wires : Fin k → Fin o) →
    (B.appendOr k wires).size = B.size + 1 ∧
    ∀ v, (B.appendOr k wires).eval v = (List.finRange k).any fun i => B.eval v (wires i)
  | _, _, 0, .id, _, _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _ + 1, .cons _ rest, k, wires => by
    obtain ⟨hs, he⟩ := rest.appendOr_spec k wires
    exact ⟨by simp [appendOr, size, ACCLayers.size, hs, Nat.add_assoc], fun v => by simp [appendOr, eval, ACCLayers.eval, he]⟩

private def emptyBundle (m : Nat) : (r : Nat) → LayerBundle m 0 0 r
  | 0 => .id
  | r + 1 => .cons Fin.elim0 (emptyBundle m r)

private def stackCircuits {m n d : Nat} : (k : Nat) → (Fin k → LayeredACCCircuit m n d) →
    Σ w o, (Fin w → ThresholdGate n) × LayerBundle m w o d × (Fin k → Fin o)
  | 0, _ => ⟨0, 0, Fin.elim0, emptyBundle m d, Fin.elim0⟩
  | k + 1, Cs =>
    let r1 := LayerBundle.ofLayers (Cs 0).layers
    let r2 := stackCircuits k (fun i => Cs i.succ)
    ⟨(Cs 0).thrWidth + r2.1, r1.1 + r2.2.1,
      Fin.addCases (motive := fun _ => ThresholdGate n) (Cs 0).thr r2.2.2.1,
      r1.2.1.par r2.2.2.2.1,
      Fin.cases (r1.2.2.castAdd r2.2.1) (fun j => (r2.2.2.2.2 j).natAdd r1.1)⟩

/-- Disjunction of `k` `ACC[m] ∘ THR` circuits of depth `d` into one circuit of depth `d + 1`. -/
def LayeredACCCircuit.disjoin {m n d : Nat} (k : Nat) (Cs : Fin k → LayeredACCCircuit m n d) :
    LayeredACCCircuit m n (d + 1) :=
  let ⟨w, _, t, b, outs⟩ := stackCircuits k Cs
  ⟨w, t, b.appendOr k outs⟩

theorem LayeredACCCircuit.disjoin_spec {m n d : Nat} (k : Nat) (Cs : Fin k → LayeredACCCircuit m n d) :
    (disjoin k Cs).size ≤ ((List.finRange k).map fun i => (Cs i).size).sum + 2 ∧
    ∀ x : Transcript n, (disjoin k Cs).eval x = (List.finRange k).any fun i => (Cs i).eval x := by
  have hstack : ∀ (k : Nat) (Cs : Fin k → LayeredACCCircuit m n d),
      let r := stackCircuits k Cs
      r.1 + r.2.2.2.1.size ≤ ((List.finRange k).map fun i => (Cs i).size).sum ∧
      ∀ (x : Transcript n) (i : Fin k),
        r.2.2.2.1.eval (fun t => (r.2.2.1 t).eval x) (r.2.2.2.2 i) = (Cs i).eval x := by
    intro k; induction k with
    | zero =>
      intro Cs
      have he : ∀ r, (emptyBundle m r).size = 0 := fun r => by
        induction r with | zero => rfl | succ r ih => simp [emptyBundle, LayerBundle.size, ih]
      exact ⟨by simp [stackCircuits, he], fun _ i => i.elim0⟩
    | succ k ih =>
      intro Cs
      obtain ⟨hs2, he2⟩ := ih (fun i => Cs i.succ)
      obtain ⟨hs1, he1⟩ := LayerBundle.ofLayers_spec (Cs 0).layers
      obtain ⟨hsp, hep⟩ := LayerBundle.par_spec (LayerBundle.ofLayers (Cs 0).layers).2.1 (stackCircuits k (fun i => Cs i.succ)).2.2.2.1
      refine ⟨by
        simp only [stackCircuits, hsp, hs1, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        have : (Cs 0).size = (Cs 0).thrWidth + (Cs 0).layers.size + 1 := rfl
        have hs2' : (stackCircuits k fun i => Cs i.succ).1 + (stackCircuits k fun i => Cs i.succ).2.2.2.1.size ≤
            ((List.finRange k).map fun i => (Cs i.succ).size).sum := hs2
        have hcomp : List.map ((fun i => (Cs i).size) ∘ Fin.succ) (List.finRange k) =
            (List.finRange k).map fun i => (Cs i.succ).size := rfl
        rw [hcomp]; omega, fun x i => ?_⟩
      obtain ⟨hp1, hp2⟩ := hep (fun t => (Fin.addCases (motive := fun _ => ThresholdGate n) (Cs 0).thr (stackCircuits k (fun i => Cs i.succ)).2.2.1 t).eval x)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [stackCircuits, Fin.cases_zero]
        exact (hp1 _).trans (by
          have h1 : (fun t => (Fin.addCases (motive := fun _ => ThresholdGate n) (Cs 0).thr (stackCircuits k fun i => Cs i.succ).2.2.1 (t.castAdd _)).eval x) =
              fun t => ((Cs 0).thr t).eval x := funext fun t => by simp
          rw [h1]; exact he1 _)
      · simp only [stackCircuits, Fin.cases_succ]
        exact (hp2 ((stackCircuits k fun i => Cs i.succ).2.2.2.2 j)).trans (by
          have h2 : (fun t => (Fin.addCases (motive := fun _ => ThresholdGate n) (Cs 0).thr (stackCircuits k fun i => Cs i.succ).2.2.1 (t.natAdd _)).eval x) =
              fun t => ((stackCircuits k fun i => Cs i.succ).2.2.1 t).eval x := funext fun t => by simp
          rw [h2]; exact he2 x j)
  obtain ⟨hs, he⟩ := hstack k Cs
  obtain ⟨hsa, hea⟩ := (stackCircuits k Cs).2.2.2.1.appendOr_spec k (stackCircuits k Cs).2.2.2.2
  refine ⟨by
    change (stackCircuits k Cs).1 + ((stackCircuits k Cs).2.2.2.1.appendOr k (stackCircuits k Cs).2.2.2.2).size + 1 ≤ _
    rw [hsa]
    have hs' : (stackCircuits k Cs).1 + (stackCircuits k Cs).2.2.2.1.size ≤ ((List.finRange k).map fun i => (Cs i).size).sum := hs
    omega, fun x => ?_⟩
  change ((stackCircuits k Cs).2.2.2.1.appendOr k (stackCircuits k Cs).2.2.2.2).eval (fun t => ((stackCircuits k Cs).2.2.1 t).eval x) = _
  rw [hea]
  exact Bool.eq_iff_iff.mpr <| by simp [he x]

/-! ### 4. Fixed-topology template encodings are projections -/

/-- A transcript-dependent bit list is a projection list if every bit is a fixed `ProjectionAtom n`. -/
def IsProjList (n : Nat) (f : Transcript n → List Bool) : Prop :=
  ∃ atoms : List (ProjectionAtom n), ∀ x, f x = atoms.map (·.eval x)

theorem isProjList_const (n : Nat) (bs : List Bool) : IsProjList n (fun _ => bs) :=
  ⟨bs.map .const, fun _ => by simp [List.map_map, Function.comp_def, ProjectionAtom.eval]⟩

theorem isProjList_append {n : Nat} {f g : Transcript n → List Bool}
    (hf : IsProjList n f) (hg : IsProjList n g) : IsProjList n (fun x => f x ++ g x) := by
  obtain ⟨af, haf⟩ := hf; obtain ⟨ag, hag⟩ := hg
  exact ⟨af ++ ag, fun x => by simp [haf, hag]⟩

theorem isProjList_length {n : Nat} {f : Transcript n → List Bool} (hf : IsProjList n f)
    (x : Transcript n) : (f x).length = (f (zeroTranscript n)).length := by
  obtain ⟨a, ha⟩ := hf; simp [ha]

theorem isProjList_flatMap {n k : Nat} {f : Fin k → Transcript n → List Bool}
    (hf : ∀ i, IsProjList n (f i)) :
    IsProjList n (fun x => (List.finRange k).flatMap fun i => f i x) := by
  classical
  choose atoms ha using hf
  exact ⟨(List.finRange k).flatMap atoms, fun x => by simp [ha, List.map_flatMap]⟩

theorem isProjList_frame {n : Nat} {f g : Transcript n → List Bool}
    (hf : IsProjList n f) (hg : IsProjList n g) : IsProjList n (fun x => frame (f x) (g x)) := by
  obtain ⟨af, haf⟩ := hf; obtain ⟨ag, hag⟩ := hg
  refine ⟨(unary af.length).map .const ++ af ++ ag, fun x => ?_⟩
  simp [frame, haf, hag, List.map_map, Function.comp_def, ProjectionAtom.eval, List.append_assoc]

theorem isProjList_frameWords {n k : Nat} {f : Fin k → Transcript n → List Bool}
    (hf : ∀ i, IsProjList n (f i)) :
    IsProjList n (fun x => frameWords (List.ofFn fun i => f i x)) := by
  have h1 : ∀ x, frameWords (List.ofFn fun i => f i x) =
      unary k ++ (List.finRange k).flatMap fun i => frame (f i x) [] := fun x => by
    simp [frameWords, frame, List.ofFn_eq_map, List.flatMap_map]
  simp only [h1]
  exact isProjList_append (isProjList_const n _) (isProjList_flatMap fun i => isProjList_frame (hf i) (isProjList_const n []))

def FormulaTemplate.renameInputs {α β : Type} {n : Nat} (g : α → β) :
    FormulaTemplate α n → FormulaTemplate β n
  | .atom a => .atom a
  | .input w => .input (g w)
  | .neg t => .neg (t.renameInputs g)
  | .all args => .all fun j => (args j).renameInputs g
  | .any args => .any fun j => (args j).renameInputs g

theorem FormulaTemplate.instantiate_rename {α β : Type} {n : Nat} (g : α → β)
    (T : FormulaTemplate α n) (x : Transcript n) :
    (T.renameInputs g).instantiate x = (T.instantiate x).renameInputs g := by
  induction T with
  | atom _ | input _ => rfl
  | neg _ ih => simp [renameInputs, instantiate, UnboundedFormula.renameInputs, ih]
  | all _ ih => simp only [renameInputs, instantiate, UnboundedFormula.renameInputs]; congr 1; exact funext ih
  | any _ ih => simp only [renameInputs, instantiate, UnboundedFormula.renameInputs]; congr 1; exact funext ih

theorem isProjList_formula {n w : Nat} (T : FormulaTemplate (Fin w) n) :
    IsProjList n (fun x => encodeFormula (T.instantiate x)) := by
  induction T with
  | atom a => exact ⟨[.const false, .const false, a], fun _ => rfl⟩
  | input j => exact isProjList_const n ([false, true, false] ++ unary j.val)
  | neg _ ih => exact isProjList_append (isProjList_const n [false, true, true]) ih
  | @all k _ ih =>
    exact isProjList_append (isProjList_const n ([true, false, false] ++ unary k)) (isProjList_flatMap ih)
  | @any k _ ih =>
    exact isProjList_append (isProjList_const n ([true, false, true] ++ unary k)) (isProjList_flatMap ih)

theorem isProjList_circuit {n w : Nat} (T : CircuitTemplate w n) :
    IsProjList n (fun x => encodeCircuit (T.instantiate x)) := by
  obtain ⟨a, ha⟩ := isProjList_append (isProjList_const n (unary T.gateCount ++ unary T.output.val))
    (isProjList_flatMap fun i => isProjList_formula (T.gate i))
  exact ⟨a, fun x => by simpa [encodeCircuit, CircuitTemplate.instantiate, encodeFields, List.append_assoc] using ha x⟩

private theorem isProjList_remap_formulaBits {n w : Nat} (T : CircuitTemplate w n)
    (f : Nat → Nat) (M : Nat) (hM : ∀ (i : Fin T.gateCount) (j : Fin (w + i.val)), f j.val < M) :
    IsProjList n (fun x => remapFormulaBits f (encodeFields fun i => encodeFormula ((T.instantiate x).gate i))) := by
  have heq : ∀ x, remapFormulaBits f (encodeFields fun i => encodeFormula ((T.instantiate x).gate i)) =
      (List.finRange T.gateCount).flatMap fun i => encodeFormula (((T.instantiate x).gate i).renameInputs fun j => ⟨f j.val, hM i j⟩) :=
    fun x => remapFormulaBits_append_formulas (fun _ => M) (fun i => w + i.val) f
      (fun i j => ⟨f j.val, hM i j⟩) (fun _ _ => rfl) (fun i => (T.instantiate x).gate i)
  obtain ⟨a, ha⟩ := isProjList_flatMap (f := fun i x => encodeFormula (((T.gate i).renameInputs fun j => ⟨f j.val, hM i j⟩).instantiate x))
    fun i => isProjList_formula ((T.gate i).renameInputs fun j => ⟨f j.val, hM i j⟩)
  exact ⟨a, fun x => by
    dsimp only; rw [heq x]
    have hax : (List.finRange T.gateCount).flatMap (fun i => encodeFormula (((T.gate i).renameInputs fun j => ⟨f j.val, hM i j⟩).instantiate x)) =
        a.map (·.eval x) := ha x
    rw [← hax]; congr 1; funext i; exact congrArg encodeFormula (FormulaTemplate.instantiate_rename _ _ x).symm⟩

theorem isProjList_game {n : Nat} (T : GameTemplate n) :
    IsProjList n (fun x => encodeGame (T.instantiate x)) := by
  unfold encodeGame
  refine isProjList_append (isProjList_append (isProjList_append (isProjList_append (isProjList_const n _) (isProjList_const n _)) (isProjList_const n _)) (isProjList_const n _))
    (isProjList_append (isProjList_const n _) (isProjList_frame (isProjList_frameWords fun j => isProjList_circuit (T.question₁ j))
      (isProjList_frame (isProjList_frameWords fun j => isProjList_circuit (T.question₂ j)) (isProjList_circuit T.accept))))
  |> fun h => by
    obtain ⟨a, ha⟩ := h; exact ⟨a, fun x => by simpa [GameTemplate.instantiate, List.append_assoc] using ha x⟩

theorem isProjList_compileGame {n : Nat} (T : GameTemplate n) (K : Nat) :
    IsProjList n (fun x => GlobalRankEncoding.encodeInstance (compileGame (T.instantiate x) K)) := by
  let G0 := T.instantiate (zeroTranscript n)
  let q := gameQueries T.r T.q₁ T.q₂ T.a₁ T.a₂
  let M := q + T.r + T.a₁ + T.a₂ + total (fun j => (T.question₁ j).gateCount) +
    total (fun j => (T.question₂ j).gateCount) + T.accept.gateCount + 1
  have hq1 : IsProjList n (fun x => (List.finRange T.q₁).flatMap fun j =>
      remapFormulaBits (remapWireNat q T.r (0 + GateBank.prefixGates G0.question₁ j.val) tapeWireNat)
        (encodeFields fun i => encodeFormula (((T.question₁ j).instantiate x).gate i))) :=
    isProjList_flatMap fun j => isProjList_remap_formulaBits (T.question₁ j) _ M fun i k => by
      have hp : GateBank.prefixGates G0.question₁ j.val + i.val < total (fun j => (T.question₁ j).gateCount) := by
        have := prefixGates_add_le' G0.question₁ j
        simp only [GateBank.prefixGates, total, G0, GameTemplate.instantiate, CircuitTemplate.instantiate,
          List.take_of_length_le (show (List.finRange T.q₁).length ≤ T.q₁ by simp)] at this ⊢; omega
      unfold remapWireNat tapeWireNat; split <;> omega
  have hq2 : IsProjList n (fun x => (List.finRange T.q₂).flatMap fun j =>
      remapFormulaBits (remapWireNat q T.r (q1Total G0 + GateBank.prefixGates G0.question₂ j.val) tapeWireNat)
        (encodeFields fun i => encodeFormula (((T.question₂ j).instantiate x).gate i))) :=
    isProjList_flatMap fun j => isProjList_remap_formulaBits (T.question₂ j) _ M fun i k => by
      have hp : GateBank.prefixGates G0.question₂ j.val + i.val < total (fun j => (T.question₂ j).gateCount) := by
        have := prefixGates_add_le' G0.question₂ j
        simp only [GateBank.prefixGates, total, G0, GameTemplate.instantiate, CircuitTemplate.instantiate,
          List.take_of_length_le (show (List.finRange T.q₂).length ≤ T.q₂ by simp)] at this ⊢; omega
      have hqt : q1Total G0 = total (fun j => (T.question₁ j).gateCount) := by
        simp [q1Total, GateBank.prefixGates, total, G0, GameTemplate.instantiate, CircuitTemplate.instantiate,
          List.take_of_length_le (show (List.finRange T.q₁).length ≤ T.q₁ by simp)]
      unfold remapWireNat tapeWireNat; split <;> omega
  have hacc : IsProjList n (fun x =>
      remapFormulaBits (remapWireNat q (T.r + T.a₁ + T.a₂) (accBase G0) (acceptWireNat T.r T.q₁ T.q₂ T.a₁))
        (encodeFields fun i => encodeFormula ((T.accept.instantiate x).gate i))) :=
    isProjList_remap_formulaBits T.accept _ M fun i k => by
      have hab : accBase G0 = total (fun j => (T.question₁ j).gateCount) + total (fun j => (T.question₂ j).gateCount) := by
        simp [accBase, q1Total, q2Total, GateBank.prefixGates, total, G0, GameTemplate.instantiate, CircuitTemplate.instantiate,
          List.take_of_length_le (show (List.finRange T.q₁).length ≤ T.q₁ by simp),
          List.take_of_length_le (show (List.finRange T.q₂).length ≤ T.q₂ by simp)]
      unfold remapWireNat acceptWireNat
      have hq' : q = T.r + 1 + (1 + T.q₁ + T.q₂ + (2 * T.a₁ + 2 * T.a₂)) := rfl
      split
      · split <;> [omega; (split <;> omega)]
      · omega
  have hcomb := isProjList_append
    (isProjList_append (isProjList_append (isProjList_const n
      (unary q ++ encodeSigns (compileSigns T.r T.q₁ T.q₂ T.a₁ T.a₂) ++
       unary ((compileGameBank G0).gateCount + 1) ++ unary (q + (compileGameBank G0).gateCount))) hq1) hq2)
    (isProjList_append hacc (isProjList_const n
      (encodeFormula (finalGameFormula T.r T.q₁ T.q₂ T.a₁ T.a₂ (compileGameBank G0).gateCount
        (fun j => ⟨q1OutNat G0 j, q1OutNat_lt G0 j⟩) (fun j => ⟨q2OutNat G0 j, q2OutNat_lt G0 j⟩)
        ⟨accOutNat G0, accOutNat_lt G0⟩) ++ encodeNat K)))
  obtain ⟨atoms, ha⟩ := hcomb
  refine ⟨atoms, fun x => (Eq.trans ?_ (ha x))⟩
  have htot : (compileGameBank (T.instantiate x)).gateCount = (compileGameBank G0).gateCount := by
    simp only [compileGameBank_gateCount, totalSubGates, accBase, q1Total, q2Total, GateBank.prefixGates,
      G0, GameTemplate.instantiate, CircuitTemplate.instantiate]
  have hfin : ∀ (g1 g2 : Nat) (eg : g1 = g2)
      (o1 : Fin T.q₁ → Fin (q + g1)) (o1' : Fin T.q₁ → Fin (q + g2))
      (o2 : Fin T.q₂ → Fin (q + g1)) (o2' : Fin T.q₂ → Fin (q + g2))
      (oa : Fin (q + g1)) (oa' : Fin (q + g2)),
      (∀ j, (o1 j).val = (o1' j).val) → (∀ j, (o2 j).val = (o2' j).val) → oa.val = oa'.val →
      encodeFormula (finalGameFormula T.r T.q₁ T.q₂ T.a₁ T.a₂ g1 o1 o2 oa) =
      encodeFormula (finalGameFormula T.r T.q₁ T.q₂ T.a₁ T.a₂ g2 o1' o2' oa') := by
    intro g1 g2 eg o1 o1' o2 o2' oa oa' e1 e2 ea; subst eg
    rw [show o1 = o1' from funext fun j => Fin.ext (e1 j),
        show o2 = o2' from funext fun j => Fin.ext (e2 j), Fin.ext ea]
  dsimp only
  refine (compileGame_encode_eq (T.instantiate x) K).trans ?_
  dsimp only
  have hfe : encodeFormula (finalGameFormula (T.instantiate x).r (T.instantiate x).q₁ (T.instantiate x).q₂
      (T.instantiate x).a₁ (T.instantiate x).a₂ (compileGameBank (T.instantiate x)).gateCount
      (fun j => ⟨q1OutNat (T.instantiate x) j, q1OutNat_lt (T.instantiate x) j⟩)
      (fun j => ⟨q2OutNat (T.instantiate x) j, q2OutNat_lt (T.instantiate x) j⟩)
      ⟨accOutNat (T.instantiate x), accOutNat_lt (T.instantiate x)⟩) =
    encodeFormula (finalGameFormula T.r T.q₁ T.q₂ T.a₁ T.a₂ (compileGameBank G0).gateCount
      (fun j => ⟨q1OutNat G0 j, q1OutNat_lt G0 j⟩) (fun j => ⟨q2OutNat G0 j, q2OutNat_lt G0 j⟩)
      ⟨accOutNat G0, accOutNat_lt G0⟩) := hfin _ _ htot _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) rfl
  simp only [List.append_assoc]
  rw [hfe, htot]
  rfl

private def constFormulaT {α : Type} (n : Nat) : UnboundedFormula α → FormulaTemplate α n
  | .literal b => .atom (.const b)
  | .input w => .input w
  | .neg p => .neg (constFormulaT n p)
  | .all args => .all fun j => constFormulaT n (args j)
  | .any args => .any fun j => constFormulaT n (args j)

private theorem constFormulaT_inst {α : Type} {n : Nat} (p : UnboundedFormula α) (x : Transcript n) :
    (constFormulaT n p).instantiate x = p := by
  induction p with
  | literal _ | input _ => rfl
  | neg _ ih => simp [constFormulaT, FormulaTemplate.instantiate, ih]
  | all _ ih => simp only [constFormulaT, FormulaTemplate.instantiate]; congr 1; exact funext ih
  | any _ ih => simp only [constFormulaT, FormulaTemplate.instantiate]; congr 1; exact funext ih

private def appendBankT {m k n : Nat} (wire : Fin k → Fin m)
    (B : Σ g : Nat, (i : Fin g) → FormulaTemplate (Fin (m + i.val)) n)
    (C : CircuitTemplate k n) :
    Σ g : Nat, (i : Fin g) → FormulaTemplate (Fin (m + i.val)) n :=
  ⟨B.1 + C.gateCount, fun i =>
    if hi : i.val < B.1 then B.2 ⟨i.val, hi⟩
    else (C.gate ⟨i.val - B.1, by omega⟩).renameInputs fun j =>
      ⟨(remapWireFin (base := B.1) wire j).val, by
        have := (remapWireFin (base := B.1) wire j).isLt; dsimp only at this; omega⟩⟩

private def appendArrBankT {m k n : Nat} (wire : Fin k → Fin m)
    (B : Σ g : Nat, (i : Fin g) → FormulaTemplate (Fin (m + i.val)) n) :
    {t : Nat} → (Fin t → CircuitTemplate k n) →
    Σ g : Nat, (i : Fin g) → FormulaTemplate (Fin (m + i.val)) n
  | 0, _ => B
  | _ + 1, Cs => appendBankT wire (appendArrBankT wire B (Fin.init Cs)) (Cs (Fin.last _))

theorem isProjList_compileProbeMinRank {n : Nat} (T : GameTemplate n) (K : Nat) :
    IsProjList n (fun x => encodeMinRank (compileProbeMinRank (compileGame (T.instantiate x) K))) := by
  let q := gameQueries T.r T.q₁ T.q₂ T.a₁ T.a₂
  let h := probeWidth q
  let G0 := T.instantiate (zeroTranscript n)
  let N := h + q
  let instB : {m : Nat} → (Σ g : Nat, (i : Fin g) → FormulaTemplate (Fin (m + i.val)) n) →
      Transcript n → GateBank m :=
    fun ⟨g, gate⟩ x => ⟨g, fun i => (gate i).instantiate x⟩
  have hInstAppend : ∀ {m k : Nat} (wire : Fin k → Fin m) B (C : CircuitTemplate k n) (x : Transcript n),
      instB (appendBankT wire B C) x = (instB B x).append wire (C.instantiate x) := by
    intro m k wire ⟨gB, gateB⟩ C x
    unfold instB appendBankT GateBank.append
    dsimp only; congr 1; funext i; split
    · rfl
    · exact FormulaTemplate.instantiate_rename _ _ x
  have hInstArr : ∀ {m k t : Nat} (wire : Fin k → Fin m) B (Cs : Fin t → CircuitTemplate k n) (x : Transcript n),
      instB (appendArrBankT wire B Cs) x = GateBank.appendArray wire (instB B x) (fun j => (Cs j).instantiate x) := by
    intro m k t wire B Cs x; induction t with
    | zero => rfl
    | succ t ih => simp only [appendArrBankT, GateBank.appendArray, hInstAppend, ih]; rfl
  let tw := tapeWire T.r T.q₁ T.q₂ T.a₁ T.a₂
  let aw := acceptWire T.r T.q₁ T.q₂ T.a₁ T.a₂
  let bankT := appendBankT aw (appendArrBankT tw (appendArrBankT tw ⟨0, fun i => i.elim0⟩ T.question₁) T.question₂) T.accept
  have hBankEq : ∀ x, instB bankT x = compileGameBank (T.instantiate x) := fun x => by
    simp only [bankT, hInstAppend, hInstArr, compileGameBank, GameTemplate.instantiate, tw, aw, instB, GateBank.empty]
    have hemp : ({ gateCount := 0, gate := fun i => FormulaTemplate.instantiate x i.elim0 } : GateBank q) =
        { gateCount := 0, gate := fun i => i.elim0 } := by congr 1; funext i; exact i.elim0
    rw [hemp]
  have hBgc : ∀ x, (compileGameBank (T.instantiate x)).gateCount = bankT.1 := fun x =>
    (congrArg GateBank.gateCount (hBankEq x)).symm
  let finF := finalGameFormula T.r T.q₁ T.q₂ T.a₁ T.a₂ bankT.1
    (fun j => ⟨q1OutNat G0 j, by rw [← hBgc (zeroTranscript n)]; exact q1OutNat_lt G0 j⟩)
    (fun j => ⟨q2OutNat G0 j, by rw [← hBgc (zeroTranscript n)]; exact q2OutNat_lt G0 j⟩)
    ⟨accOutNat G0, by rw [← hBgc (zeroTranscript n)]; exact accOutNat_lt G0⟩
  let outT : CircuitTemplate q n :=
    ⟨bankT.1 + 1, fun i => if hi : i.val < bankT.1 then bankT.2 ⟨i.val, hi⟩
      else cast (congrArg (fun t => FormulaTemplate (Fin t) n) (by omega)) (constFormulaT n finF), ⟨q + bankT.1, by omega⟩⟩
  have hOutEq : ∀ x, outT.instantiate x = compileOutput (T.instantiate x) := by
    intro x
    have hpush : ∀ (B1 B2 : GateBank q) (hB : B1 = B2)
        (f1 : UnboundedFormula (Fin (q + B1.gateCount))) (f2 : UnboundedFormula (Fin (q + B2.gateCount))),
        HEq f1 f2 → B1.pushOutput f1 = B2.pushOutput f2 := by
      intro B1 B2 hB f1 f2 hf; subst hB; cases hf; rfl
    have h1Aux : ∀ (bg : Nat) (bgate : (i : Fin bg) → FormulaTemplate (Fin (q + i.val)) n)
        (f : UnboundedFormula (Fin (q + bg))),
        ({ gateCount := bg + 1,
           gate := fun i => if hi : i.val < bg then bgate ⟨i.val, hi⟩
             else cast (congrArg (fun t => FormulaTemplate (Fin t) n) (by omega)) (constFormulaT n f),
           output := ⟨q + bg, by omega⟩ } : CircuitTemplate q n).instantiate x =
        (⟨bg, fun i => (bgate i).instantiate x⟩ : GateBank q).pushOutput f := by
      intro bg bgate f
      unfold CircuitTemplate.instantiate GateBank.pushOutput
      dsimp only; congr 1; funext i; split
      · rfl
      · have hcast : ∀ (a b : Nat) (e : a = b) (ft : FormulaTemplate (Fin a) n),
            (cast (congrArg (fun t => FormulaTemplate (Fin t) n) e) ft).instantiate x =
            cast (congrArg (fun t => UnboundedFormula (Fin t)) e) (ft.instantiate x) := by
          intro a b e ft; subst e; rfl
        rw [hcast _ _ (by omega), constFormulaT_inst]
    have h1 : outT.instantiate x = (instB bankT x).pushOutput finF := h1Aux bankT.1 bankT.2 finF
    refine h1.trans (hpush _ _ (hBankEq x) _ _ ?_)
    have hcongr : ∀ (g1 g2 : Nat) (eg : g1 = g2)
        (o1 : Fin T.q₁ → Fin (q + g1)) (o1' : Fin T.q₁ → Fin (q + g2))
        (o2 : Fin T.q₂ → Fin (q + g1)) (o2' : Fin T.q₂ → Fin (q + g2))
        (oa : Fin (q + g1)) (oa' : Fin (q + g2)),
        (∀ j, (o1 j).val = (o1' j).val) → (∀ j, (o2 j).val = (o2' j).val) → oa.val = oa'.val →
        HEq (finalGameFormula T.r T.q₁ T.q₂ T.a₁ T.a₂ g1 o1 o2 oa)
            (finalGameFormula T.r T.q₁ T.q₂ T.a₁ T.a₂ g2 o1' o2' oa') := by
      intro g1 g2 eg o1 o1' o2 o2' oa oa' e1 e2 ea; subst eg
      rw [show o1 = o1' from funext fun j => Fin.ext (e1 j),
          show o2 = o2' from funext fun j => Fin.ext (e2 j), Fin.ext ea]
    exact hcongr _ _ (hBgc x).symm _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) rfl
  have hGated : IsProjList n (fun x => encodeCircuit (probeGatedOutput (outT.instantiate x))) := by
    let gc := outT.gateCount
    let M := N + gc
    have heq : ∀ x, encodeCircuit (probeGatedOutput (outT.instantiate x)) =
        unary (gc + 1) ++ unary (N + gc) ++
          remapFormulaBits (fun k => h + k) (encodeFields fun i => encodeFormula ((outT.instantiate x).gate i)) ++
          ([true, false, false] ++ unary 2 ++
            encodeFormula (modeEqFormula h (by omega : h ≤ N + gc) 0) ++
            [false, true, false] ++ unary (h + outT.output.val)) := fun x =>
      encode_probeGatedOutput (outT.instantiate x)
    simp only [heq]
    exact isProjList_append
      (isProjList_append (isProjList_const n _)
        (isProjList_remap_formulaBits outT (fun k => h + k) M fun i j => by dsimp [M, N, gc]; omega))
      (isProjList_const n _)
  have hLoc : ∀ k : Fin (N + 1), IsProjList n (fun x => encodeCircuit ((compileProbeMinRank (compileGame (T.instantiate x) K)).localCircuit k)) := by
    have hstep : ∀ (x : Transcript n) (k : Fin (N + 1)),
        encodeCircuit ((compileProbeMinRank (compileGame (T.instantiate x) K)).localCircuit k) =
        encodeCircuit (Fin.lastCases (motive := fun j : Fin (N + 1) => BooleanCircuit j.val)
          (probeGatedOutput (compileOutput (T.instantiate x)))
          (probeNoLastLocal (compileSigns T.r T.q₁ T.q₂ T.a₁ T.a₂)) k) := fun _ _ => rfl
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · obtain ⟨a, ha⟩ := hGated
      exact ⟨a, fun x => (hstep x (Fin.last N)).trans (by rw [Fin.lastCases_last, ← hOutEq x]; exact ha x)⟩
    · refine ⟨(encodeCircuit (probeNoLastLocal (compileSigns T.r T.q₁ T.q₂ T.a₁ T.a₂) j)).map ProjectionAtom.const, fun x => ?_⟩
      exact (hstep x j.castSucc).trans (by rw [Fin.lastCases_castSucc, List.map_map]; exact (List.map_id _).symm)
  obtain ⟨a, ha⟩ := isProjList_append (isProjList_const n (unary (N + 1)))
    (isProjList_frame (isProjList_frameWords hLoc)
      (isProjList_frame (isProjList_const n (encodeCircuit (BooleanCircuit.projection (Fin.last N)))) (isProjList_const n (encodeNat K))))
  exact ⟨a, fun x => ha x⟩

private theorem encodeGame_length_compile_le {n : Nat} (T : GameTemplate n) (K : Nat) :
    ∀ C : Generator,
      (∀ G K', C.generate (frame (encodeGame G) (encodeNat K')) = GlobalRankEncoding.encodeInstance (compileGame G K')) →
      (GlobalRankEncoding.encodeInstance (compileGame (T.instantiate (zeroTranscript n)) K)).length ≤
        C.queryClock.eval (2 * (encodeGame (T.instantiate (zeroTranscript n))).length + 1 + (encodeNat K).length) := by
  intro C hC
  have := generator_output_length C (frame (encodeGame (T.instantiate (zeroTranscript n))) (encodeNat K))
  rw [hC] at this
  exact this.trans (poly_mono C.queryClock (by simp [frame, unary_length]; omega))

/-! ### 5. G5 main theorems: projection reductions and Williams lower bounds -/

private theorem poly_encode_nat_two_pow (k : Nat) : (encodeNat (2 ^ k)).length = k + 1 := by
  rw [encodeNat_two_pow]; simp

private theorem template_r_le_encode (G : SuccinctGame) : G.r ≤ (encodeGame G).length := by
  simp [encodeGame, unary_length]; omega

theorem g5_projection_to_global_gap {L : List Bool → Prop} (proto : FixedTopologyMIPProtocol L)
    (p : Polynomial Nat) : Nonempty (ProjectionReduction L (globalRankGap p)) := by
  classical
  obtain ⟨Cg, hC, _, _⟩ := compileGame_polytime
  obtain ⟨pE, hpE⟩ := proto.polyEncoded
  have hPL (n : Nat) := isProjList_compileGame (proto.template n) (2 ^ ((proto.template n).r + 1))
  choose atoms hatoms using hPL
  let lenPoly : Polynomial Nat := Cg.queryClock.comp (Polynomial.C 3 * pE + Polynomial.C 3)
  have hLen (n : Nat) : (atoms n).length ≤ lenPoly.eval n := by
    let G0 := (proto.template n).instantiate (zeroTranscript n)
    have h0 : (atoms n).length = (GlobalRankEncoding.encodeInstance (compileGame G0 (2 ^ ((proto.template n).r + 1)))).length := by
      have ha := hatoms n (zeroTranscript n); dsimp only at ha; rw [ha]; simp
    rw [h0]
    have h1 := encodeGame_length_compile_le (proto.template n) (2 ^ ((proto.template n).r + 1)) Cg hC
    have hr : (proto.template n).r ≤ (encodeGame G0).length := template_r_le_encode G0
    have he := hpE n
    have hk := poly_encode_nat_two_pow ((proto.template n).r + 1)
    exact h1.trans (by simp only [lenPoly, eval_comp, eval_add, eval_mul, eval_C]; exact poly_mono Cg.queryClock (by have hr' : (proto.template n).r ≤ (encodeGame ((proto.template n).instantiate (zeroTranscript n))).length := hr; omega))
  obtain ⟨cut, hcut⟩ := Diagonal.dominates ((p.comp lenPoly + Polynomial.C 1) ^ 2)
  refine ⟨⟨cut, fun n => (atoms n).length, ⟨lenPoly, hLen⟩, fun n => (atoms n).get, fun n x hx => ?_⟩⟩
  have hev : List.ofFn (Projection.eval (atoms n).get x) =
      GlobalRankEncoding.encodeInstance (compileGame (proto.game (List.ofFn x)) (2 ^ ((proto.game (List.ofFn x)).r + 1))) := by
    rw [proto.matchesTemplate n x]
    have ha := hatoms n x; dsimp only at ha
    change List.ofFn (Projection.eval (atoms n).get x) = GlobalRankEncoding.encodeInstance (compileGame ((proto.template n).instantiate x) (2 ^ ((proto.template n).r + 1)))
    rw [ha]; apply List.ext_getElem (by simp); intro i _ _; simp [Projection.eval]
  change _ ∧ _; rw [show List.ofFn (Projection.eval (atoms n).get x) = _ from hev]
  set gx := proto.game (List.ofFn x)
  have hread := GlobalRankEncoding.readInstance_encode (compileGame gx (2 ^ (gx.r + 1)))
  have hM := gx.optimalCount_spec
  have hrk := compileGame_rank gx (2 ^ (gx.r + 1)) _ hM
  constructor
  · intro hl
    have heq := SuccinctGame.optimalCount_eq (proto.complete (List.ofFn x) hl)
    have h2 : 2 * gx.optimalCount = 2 ^ (gx.r + 1) := by rw [heq, pow_succ']
    exact ⟨_, hread, h2 ▸ hrk.1⟩
  · intro hnl
    refine ⟨_, hread, fun a ha => ?_⟩
    have hslen : (GlobalRankEncoding.encodeInstance (compileGame gx (2 ^ (gx.r + 1)))).length ≤ lenPoly.eval n := by
      rw [← hev, List.length_ofFn]; exact hLen n
    have hfac : max 1 (p.eval (GlobalRankEncoding.encodeInstance (compileGame gx (2 ^ (gx.r + 1)))).length) ≤ (p.comp lenPoly).eval n + 1 := by
      rw [eval_comp]; have : p.eval (GlobalRankEncoding.encodeInstance (compileGame gx (2 ^ (gx.r + 1)))).length ≤ p.eval (lenPoly.eval n) := poly_mono p hslen; omega
    have hsq : (max 1 (p.eval _)) ^ 2 ≤ 2 ^ n :=
      (Nat.pow_le_pow_left hfac 2).trans (by simpa [eval_pow, eval_add, eval_C] using hcut n hx)
    have hle : a ≤ 2 * gx.optimalCount := hrk.2 a ha
    have hs := proto.sound (List.ofFn x) hnl _ hM
    simp only [List.length_ofFn] at hs
    change (max 1 (p.eval _)) ^ 2 * a < 2 ^ (gx.r + 1)
    calc (max 1 (p.eval _)) ^ 2 * a ≤ 2 ^ n * (2 * gx.optimalCount) := Nat.mul_le_mul hsq hle
      _ = 2 * (2 ^ n * gx.optimalCount) := by ring
      _ < 2 * 2 ^ gx.r := Nat.mul_lt_mul_of_pos_left hs (by decide)
      _ = 2 ^ (gx.r + 1) := (pow_succ' 2 gx.r).symm

theorem g5_projection_to_min_rank_lastBit_gap {L : List Bool → Prop} (proto : FixedTopologyMIPProtocol L)
    (p : Polynomial Nat) : Nonempty (ProjectionReduction L (minRankLastBitGap p)) := by
  classical
  obtain ⟨Cg, hC, _, _⟩ := compileGame_polytime
  obtain ⟨Pg, hP⟩ := compileProbeMinRank_polytime
  obtain ⟨pE, hpE⟩ := proto.polyEncoded
  have hPL (n : Nat) := isProjList_compileProbeMinRank (proto.template n) (2 ^ ((proto.template n).r + 1))
  choose atoms hatoms using hPL
  let innerPoly : Polynomial Nat := Cg.queryClock.comp (Polynomial.C 3 * pE + Polynomial.C 3)
  let lenPoly : Polynomial Nat := Pg.queryClock.comp innerPoly
  have hLen (n : Nat) : (atoms n).length ≤ lenPoly.eval n := by
    let G0 := (proto.template n).instantiate (zeroTranscript n)
    have h0 : (atoms n).length = (encodeMinRank (compileProbeMinRank (compileGame G0 (2 ^ ((proto.template n).r + 1))))).length := by
      have ha := hatoms n (zeroTranscript n); dsimp only at ha; rw [ha]; simp
    rw [h0]
    have h1 := generator_output_length Pg (GlobalRankEncoding.encodeInstance (compileGame G0 (2 ^ ((proto.template n).r + 1))))
    rw [hP] at h1
    have h2 := encodeGame_length_compile_le (proto.template n) (2 ^ ((proto.template n).r + 1)) Cg hC
    have hr := template_r_le_encode G0; have he := hpE n
    have hk := poly_encode_nat_two_pow ((proto.template n).r + 1)
    exact h1.trans (by
      simp only [lenPoly, innerPoly, eval_comp, eval_add, eval_mul, eval_C]
      exact poly_mono Pg.queryClock (h2.trans (poly_mono Cg.queryClock (by have hr' : (proto.template n).r ≤ (encodeGame ((proto.template n).instantiate (zeroTranscript n))).length := hr; omega))))
  obtain ⟨cut, hcut⟩ := Diagonal.dominates ((p.comp lenPoly + Polynomial.C 1) ^ 2)
  refine ⟨⟨cut, fun n => (atoms n).length, ⟨lenPoly, hLen⟩, fun n => (atoms n).get, fun n x hx => ?_⟩⟩
  have hev : List.ofFn (Projection.eval (atoms n).get x) =
      encodeMinRank (compileProbeMinRank (compileGame (proto.game (List.ofFn x)) (2 ^ ((proto.game (List.ofFn x)).r + 1)))) := by
    rw [proto.matchesTemplate n x]; have ha := hatoms n x; dsimp only at ha
    change List.ofFn (Projection.eval (atoms n).get x) = encodeMinRank (compileProbeMinRank (compileGame ((proto.template n).instantiate x) (2 ^ ((proto.template n).r + 1))))
    rw [ha]; apply List.ext_getElem (by simp); intro i _ _; simp [Projection.eval]
  change _ ∧ _; rw [show List.ofFn (Projection.eval (atoms n).get x) = _ from hev]
  set gx := proto.game (List.ofFn x)
  set I := compileProbeMinRank (compileGame gx (2 ^ (gx.r + 1)))
  have hread := readMinRank_encodeMinRank I
  have hlb := compileProbeMinRank_isLastBit (compileGame gx (2 ^ (gx.r + 1)))
  have hM := gx.optimalCount_spec
  have hμ := compileProbeMinRank_mu_eq_game gx (2 ^ (gx.r + 1)) _ hM
  constructor
  · intro hl
    have heq := SuccinctGame.optimalCount_eq (proto.complete (List.ofFn x) hl)
    have h2 : 2 * gx.optimalCount = 2 ^ (gx.r + 1) := by rw [heq, pow_succ']
    exact ⟨I, hread, hlb, (minRankAtLeast_iff_optimal I hμ _).mpr (by change 2 ^ (gx.r + 1) ≤ _; omega)⟩
  · intro hnl
    refine ⟨I, hread, hlb, fun a ha => ?_⟩
    have hslen : (encodeMinRank I).length ≤ lenPoly.eval n := by rw [← hev, List.length_ofFn]; exact hLen n
    have hfac : max 1 (p.eval (encodeMinRank I).length) ≤ (p.comp lenPoly).eval n + 1 := by
      rw [eval_comp]; have : p.eval (encodeMinRank I).length ≤ p.eval (lenPoly.eval n) := poly_mono p hslen; omega
    have hsq : (max 1 (p.eval (encodeMinRank I).length)) ^ 2 ≤ 2 ^ n :=
      (Nat.pow_le_pow_left hfac 2).trans (by simpa [eval_pow, eval_add, eval_C] using hcut n hx)
    have hle : a ≤ 2 * gx.optimalCount := (minRankAtLeast_iff_optimal I hμ a).mp ha
    have hs := proto.sound (List.ofFn x) hnl _ hM
    simp only [List.length_ofFn] at hs
    calc (max 1 (p.eval (encodeMinRank I).length)) ^ 2 * a ≤ 2 ^ n * (2 * gx.optimalCount) := Nat.mul_le_mul hsq hle
      _ = 2 * (2 ^ n * gx.optimalCount) := by ring
      _ < 2 * 2 ^ gx.r := Nat.mul_lt_mul_of_pos_left hs (by decide)
      _ = I.threshold := by simp [I, compileProbeMinRank, ActualRankEncoding.toMinRank, compileProbeActual, compileGame, pow_succ']

theorem g5_projection_to_min_rank_gap {L : List Bool → Prop} (proto : FixedTopologyMIPProtocol L)
    (p : Polynomial Nat) : Nonempty (ProjectionReduction L (minRankGap p)) := by
  obtain ⟨R⟩ := g5_projection_to_min_rank_lastBit_gap proto p
  exact ⟨⟨R.cutoff, R.outLen, R.polyBound, R.proj, fun n x hx =>
    ⟨fun hl => by obtain ⟨I, h1, _, h2⟩ := (R.correct n x hx).1 hl; exact ⟨I, h1, h2⟩,
     fun hnl => by obtain ⟨I, h1, _, h2⟩ := (R.correct n x hx).2 hnl; exact ⟨I, h1, h2⟩⟩⟩⟩

theorem g5_no_qp_accthr_global_gap (hW : WilliamsLowerBound) (hMIP : FeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ SeparatedByQPACCThr (globalRankGap p) := by
  intro hSep
  obtain ⟨L, hL, hn⟩ := hW
  obtain ⟨proto⟩ := fixedTopology_of_feigeLovasz hMIP L hL
  obtain ⟨R⟩ := g5_projection_to_global_gap proto p
  exact hn (quasipoly_accThr_closed_under_projection R hSep)

theorem g5_no_qp_accthr_min_rank_lastBit_gap (hW : WilliamsLowerBound) (hMIP : FeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ SeparatedByQPACCThr (minRankLastBitGap p) := by
  intro hSep
  obtain ⟨L, hL, hn⟩ := hW
  obtain ⟨proto⟩ := fixedTopology_of_feigeLovasz hMIP L hL
  obtain ⟨R⟩ := g5_projection_to_min_rank_lastBit_gap proto p
  exact hn (quasipoly_accThr_closed_under_projection R hSep)

theorem g5_no_qp_accthr_min_rank_gap (hW : WilliamsLowerBound) (hMIP : FeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ SeparatedByQPACCThr (minRankGap p) := by
  intro hSep
  obtain ⟨L, hL, hn⟩ := hW
  obtain ⟨proto⟩ := fixedTopology_of_feigeLovasz hMIP L hL
  obtain ⟨R⟩ := g5_projection_to_min_rank_gap proto p
  exact hn (quasipoly_accThr_closed_under_projection R hSep)

private def constWireLayers (m : Nat) : (d : Nat) → ACCLayers m 1 d
  | 0 => .out ⟨0, Nat.zero_lt_one⟩
  | d + 1 => .cons (fun _ : Fin 1 => ⟨.and, 1, fun _ => ⟨0, Nat.zero_lt_one⟩⟩) (constWireLayers m d)

private theorem no_estimator_of_projection {L : List Bool → Prop}
    (rOf : Nat → Nat) (outLen : Nat → Nat) (pLen : ∃ q : Polynomial Nat, ∀ n, outLen n ≤ q.eval n)
    (proj : ∀ n, Projection n (outLen n)) (p : Polynomial Nat) (E : ACCThrEstimator)
    (hYes : ∀ (n : Nat) (x : Transcript n), L (List.ofFn x) →
      2 ^ (rOf n + 1) ≤ p.eval (outLen n) * E.value ((proj n).eval x))
    (hNo : ∀ (n : Nat) (x : Transcript n), ¬ L (List.ofFn x) →
      ∃ a, E.value ((proj n).eval x) ≤ p.eval (outLen n) * a ∧ 2 ^ n * a < 2 ^ (rOf n + 1)) :
    InQPACCThr L := by
  classical
  obtain ⟨qLen, hqLen⟩ := pLen
  obtain ⟨cut, hcut⟩ := Diagonal.dominates (C 2 * (p.comp qLen + C 1) ^ 2)
  let D := max (E.depth + 1) 2
  let kOf (n : Nat) := rOf n + 1 - Nat.clog 2 (p.eval (outLen n) + 1)
  let falseCirc (n : Nat) : LayeredACCCircuit E.modulus n E.depth :=
    ⟨1, fun _ => ⟨fun _ => 0, 1⟩, constWireLayers E.modulus E.depth⟩
  have hFalse : ∀ n, (falseCirc n).size = E.depth + 2 ∧ ∀ x, (falseCirc n).eval x = false := by
    intro n
    have hgo : ∀ d, (constWireLayers E.modulus d).size = d ∧ ∀ v, (constWireLayers E.modulus d).eval v = v ⟨0, Nat.zero_lt_one⟩ := by
      intro d; induction d with
      | zero => exact ⟨rfl, fun _ => rfl⟩
      | succ d ih => exact ⟨by simp [constWireLayers, ACCLayers.size, ih.1]; omega, fun v => by simp [constWireLayers, ACCLayers.eval, ih.2, ACCGate.eval, List.finRange_succ]⟩
    exact ⟨by simp [falseCirc, LayeredACCCircuit.size, (hgo E.depth).1]; omega,
      fun x => by simp [falseCirc, LayeredACCCircuit.eval, (hgo E.depth).2, ThresholdGate.eval, ThresholdGate.weightedSum]⟩
  let hiCirc (n : Nat) : LayeredACCCircuit E.modulus n D :=
    if cut ≤ n then
      let s := outLen n
      let disj := LayeredACCCircuit.disjoin (E.width s) fun j =>
        if kOf n ≤ E.width s - 1 - j.val then (E.bit s j).compProjection (proj n) else falseCirc n
      disj.padTo D (le_max_left _ _)
    else
      (LayeredACCCircuit.dnf E.modulus n (fun x => decide (L (List.ofFn x)))).padTo D (le_max_right _ _)
  refine ⟨E.modulus, D, hiCirc, ?_, fun n x => ?_⟩
  · obtain ⟨qW, hqW⟩ := E.polyWidth
    obtain ⟨cS, hcS⟩ := quasiPoly_comp_poly E.quasiSize ⟨qLen, hqLen⟩
    obtain ⟨dW, _, hdW⟩ := poly_le_pow_add_two (C (E.depth + 2) * qW.comp qLen)
    let finMax := 2 * cut + 2 ^ cut + 2
    have hSum : QuasiPoly fun n => ((List.finRange (E.width (outLen n))).map fun j => (E.bit (outLen n) j).size).sum +
        (E.depth + 2) * E.width (outLen n) := by
      refine ⟨max cS (dW + 2) + 1, fun n => ?_⟩
      set t := Nat.log2 n + 2
      have h1 : ((List.finRange (E.width (outLen n))).map fun j => (E.bit (outLen n) j).size).sum ≤ 2 ^ t ^ max cS (dW + 2) :=
        (hcS n).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by omega : 0 < t) (le_max_left cS (dW + 2))))
      have h2 : (E.depth + 2) * E.width (outLen n) ≤ 2 ^ (t ^ (dW + 2)) := by
        have ha : (E.depth + 2) * E.width (outLen n) ≤ (n + 2) ^ dW := by
          have := hdW n
          have hw : E.width (outLen n) ≤ qW.eval (qLen.eval n) := (hqW _).trans (poly_mono qW (hqLen n))
          simp only [eval_mul, eval_C, eval_comp] at this; nlinarith
        calc (E.depth + 2) * E.width (outLen n) ≤ (2 ^ t) ^ dW := ha.trans (Nat.pow_le_pow_left (add_two_le_two_pow_log2 n) dW)
          _ = 2 ^ (t * dW) := (pow_mul 2 t dW).symm
          _ ≤ 2 ^ (t ^ (dW + 2)) := Nat.pow_le_pow_right (by decide) (by
              have : dW ≤ t ^ (dW + 1) := (Nat.le_succ dW).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ t) _))
              rw [pow_succ']; exact Nat.mul_le_mul_left t this)
      have h2' : (E.depth + 2) * E.width (outLen n) ≤ 2 ^ t ^ max cS (dW + 2) :=
        h2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by omega : 0 < t) (le_max_right cS (dW + 2))))
      have h3 : 2 * 2 ^ t ^ max cS (dW + 2) ≤ 2 ^ t ^ (max cS (dW + 2) + 1) := by
        rw [← pow_succ']; apply Nat.pow_le_pow_right (by decide)
        have ht2 : 2 ≤ t := by dsimp [t]; omega
        rw [pow_succ]; have := Nat.one_le_pow (max cS (dW + 2)) t (by omega); nlinarith [ht2, this]
      exact (Nat.add_le_add h1 h2').trans (by rw [← two_mul]; exact h3)
    obtain ⟨cF, hcF⟩ := quasiPoly_add_const hSum (finMax + D + 2)
    refine ⟨cF, fun n => ?_⟩
    by_cases h : cut ≤ n
    · simp only [hiCirc, h, ↓reduceIte]
      rw [(LayeredACCCircuit.padTo_spec _ D (le_max_left _ _)).1]
      refine (Nat.add_le_add_right (LayeredACCCircuit.disjoin_spec (E.width (outLen n)) _).1 _).trans ?_
      have hle : ((List.finRange (E.width (outLen n))).map fun j =>
          (if kOf n ≤ E.width (outLen n) - 1 - j.val then (E.bit (outLen n) j).compProjection (proj n) else falseCirc n).size).sum ≤
          ((List.finRange (E.width (outLen n))).map fun j => (E.bit (outLen n) j).size).sum + (E.depth + 2) * E.width (outLen n) := by
        simp only [sum_finRange_eq]
        have : ∑ j : Fin (E.width (outLen n)),
            (if kOf n ≤ E.width (outLen n) - 1 - j.val then (E.bit (outLen n) j).compProjection (proj n) else falseCirc n).size ≤
            ∑ j : Fin (E.width (outLen n)), ((E.bit (outLen n) j).size + (E.depth + 2)) :=
          Finset.sum_le_sum fun j _ => by split <;> [ (rw [(accThr_comp_projection ..).1]; omega); (rw [(hFalse n).1]; omega) ]
        simpa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] using this
      have hcf := hcF n; dsimp only at hcf
      refine (Nat.add_le_add (Nat.add_le_add_right hle 2) (Nat.sub_le D (E.depth + 1))).trans ?_
      refine Nat.le_trans ?_ hcf
      have hsub : 2 + D ≤ finMax + D + 2 := by
        rw [Nat.add_comm 2 D, Nat.add_assoc finMax D 2]
        exact Nat.le_add_left (D + 2) finMax
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hsub _
    · simp only [hiCirc, h, ↓reduceIte]
      rw [(LayeredACCCircuit.padTo_spec _ D (le_max_right _ _)).1, (LayeredACCCircuit.dnf_spec ..).1]
      have hpow : 2 ^ n ≤ 2 ^ cut := Nat.pow_le_pow_right (by decide) (by omega)
      exact (show _ ≤ _ by dsimp [finMax]; omega).trans (hcF n)
  · by_cases h : cut ≤ n
    · simp only [hiCirc, h, ↓reduceIte, (LayeredACCCircuit.padTo_spec _ D (le_max_left _ _)).2,
        (LayeredACCCircuit.disjoin_spec _ _).2, List.any_eq_true, List.mem_finRange, true_and]
      have hiff : (∃ j : Fin (E.width (outLen n)),
          (if kOf n ≤ E.width (outLen n) - 1 - j.val then (E.bit (outLen n) j).compProjection (proj n) else falseCirc n).eval x = true) ↔
          2 ^ kOf n ≤ E.value ((proj n).eval x) := by
        rw [ACCThrEstimator.value, powTwo_le_binaryValue_iff]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hk : kOf n ≤ E.width (outLen n) - 1 - j.val
          · simp only [hk, ↓reduceIte, (accThr_comp_projection ..).2] at hj; exact ⟨j, hj, hk⟩
          · simp only [hk, ↓reduceIte, (hFalse n).2, Bool.false_eq_true] at hj
        · rintro ⟨j, hj, hk⟩
          exact ⟨j, by simp [hk, (accThr_comp_projection ..).2, hj]⟩
      rw [hiff]
      set s := outLen n; set b := Nat.clog 2 (p.eval s + 1); set est := E.value ((proj n).eval x)
      have hpb : p.eval s + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide) _
      have hb2 : 2 ^ b < 2 * (p.eval s + 1) := two_pow_clog_lt (p.eval s + 1) (Nat.succ_pos _)
      have hqle : 2 * (p.eval s + 1) ^ 2 ≤ 2 ^ n := by
        have hp : p.eval s + 1 ≤ (p.comp qLen).eval n + 1 := by
          rw [eval_comp]; exact Nat.add_le_add_right (poly_mono p (hqLen n)) 1
        exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp 2)).trans (by simpa [eval_mul, eval_pow, eval_add, eval_C] using hcut n h)
      have hprod : 2 ^ b * p.eval s ≤ 2 ^ n := by nlinarith
      constructor
      · intro hge; by_contra hnl
        obtain ⟨a, hae, hax⟩ := hNo n x hnl
        have h1 : 2 ^ b * est ≤ 2 ^ n * a :=
          (Nat.mul_le_mul_left _ hae).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right a hprod)
        by_cases hle : b ≤ rOf n + 1
        · have h2 : 2 ^ (rOf n + 1) ≤ 2 ^ b * est := by
            rw [show rOf n + 1 = b + kOf n by dsimp only [kOf]; rw [show Nat.clog 2 (p.eval (outLen n) + 1) = b from rfl]; omega, pow_add]; exact Nat.mul_le_mul_left _ hge
          omega
        · have ha0 : a = 0 := by
            have : 2 ^ (rOf n + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
            have : 2 ^ b ≤ 2 ^ n := by nlinarith
            by_contra hne; have : 1 ≤ a := Nat.pos_of_ne_zero hne; nlinarith
          rw [ha0, Nat.mul_zero, Nat.le_zero] at hae
          have hae' : est = 0 := hae
          rw [hae'] at hge; exact Nat.not_lt.mpr hge (Nat.two_pow_pos _)
      · intro hl
        have hy := hYes n x hl
        by_cases hle : b ≤ rOf n + 1
        · have h1 : 2 ^ b * 2 ^ kOf n ≤ 2 ^ b * est := by
            rw [← pow_add, show b + kOf n = rOf n + 1 by dsimp only [kOf]; rw [show Nat.clog 2 (p.eval (outLen n) + 1) = b from rfl]; omega]
            exact hy.trans (Nat.mul_le_mul_right est (show p.eval s ≤ 2 ^ b by omega))
          exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos b)
        · rw [show kOf n = 0 by dsimp only [kOf]; rw [show Nat.clog 2 (p.eval (outLen n) + 1) = b from rfl]; omega, pow_zero]
          have : 0 < 2 ^ (rOf n + 1) := Nat.two_pow_pos _
          by_contra h0; simp only [Nat.not_le, Nat.lt_one_iff] at h0
          have h0' : E.value ((proj n).eval x) = 0 := h0; rw [h0', Nat.mul_zero] at hy; omega
    · simp [hiCirc, h, (LayeredACCCircuit.padTo_spec _ D (le_max_right _ _)).2, (LayeredACCCircuit.dnf_spec ..).2]

theorem g5_no_qp_accthr_global_estimator (hW : WilliamsLowerBound) (hMIP : FeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ ∃ E : ACCThrEstimator, ACCThrApproximatesGlobal p E := by
  classical
  rintro ⟨E, hE⟩
  obtain ⟨L, hL, hn⟩ := hW
  obtain ⟨proto⟩ := fixedTopology_of_feigeLovasz hMIP L hL
  obtain ⟨Cg, hC, _, _⟩ := compileGame_polytime
  obtain ⟨pE, hpE⟩ := proto.polyEncoded
  choose atoms hatoms using fun n => isProjList_compileGame (proto.template n) (2 ^ ((proto.template n).r + 1))
  let lenPoly : Polynomial Nat := Cg.queryClock.comp (Polynomial.C 3 * pE + Polynomial.C 3)
  apply hn
  refine no_estimator_of_projection (fun n => (proto.template n).r) (fun n => (atoms n).length)
    ⟨lenPoly, fun n => by
      let G0 := (proto.template n).instantiate (zeroTranscript n)
      have h0 : (atoms n).length = (GlobalRankEncoding.encodeInstance (compileGame G0 (2 ^ ((proto.template n).r + 1)))).length := by
        have ha := hatoms n (zeroTranscript n); dsimp only at ha; rw [ha]; simp
      rw [h0]
      have h1 := encodeGame_length_compile_le (proto.template n) (2 ^ ((proto.template n).r + 1)) Cg hC
      have hr := template_r_le_encode G0; have he := hpE n; have hk := poly_encode_nat_two_pow ((proto.template n).r + 1)
      exact h1.trans (by simp only [lenPoly, eval_comp, eval_add, eval_mul, eval_C]; exact poly_mono Cg.queryClock (by have hr' : (proto.template n).r ≤ (encodeGame ((proto.template n).instantiate (zeroTranscript n))).length := hr; omega))⟩
    (fun n => (atoms n).get) p E ?_ ?_
  · intro n x hl
    have hev : List.ofFn (Projection.eval (atoms n).get x) =
        GlobalRankEncoding.encodeInstance (compileGame (proto.game (List.ofFn x)) (2 ^ ((proto.template n).r + 1))) := by
      rw [proto.matchesTemplate n x]; have ha := hatoms n x; dsimp only at ha; rw [ha]; apply List.ext_getElem (by simp); intro i _ _; simp [Projection.eval]
    have hrk := compileGame_rank (proto.game (List.ofFn x)) (2 ^ ((proto.template n).r + 1)) _ (proto.complete (List.ofFn x) hl)
    have hrEq : (proto.game (List.ofFn x)).r = (proto.template n).r := by rw [proto.matchesTemplate n x]; rfl
    rw [hrEq, show 2 * 2 ^ (proto.template n).r = 2 ^ ((proto.template n).r + 1) by rw [pow_succ']] at hrk
    exact (hE _ _ _ _ (hev ▸ GlobalRankEncoding.readInstance_encode _) hrk).1
  · intro n x hnl
    have hev : List.ofFn (Projection.eval (atoms n).get x) =
        GlobalRankEncoding.encodeInstance (compileGame (proto.game (List.ofFn x)) (2 ^ ((proto.template n).r + 1))) := by
      rw [proto.matchesTemplate n x]; have ha := hatoms n x; dsimp only at ha; rw [ha]; apply List.ext_getElem (by simp); intro i _ _; simp [Projection.eval]
    have hM := (proto.game (List.ofFn x)).optimalCount_spec
    have hrk := compileGame_rank (proto.game (List.ofFn x)) (2 ^ ((proto.template n).r + 1)) _ hM
    have hs := proto.sound (List.ofFn x) hnl _ hM
    have hrEq : (proto.game (List.ofFn x)).r = (proto.template n).r := by rw [proto.matchesTemplate n x]; rfl
    simp only [List.length_ofFn, hrEq] at hs
    exact ⟨2 * (proto.game (List.ofFn x)).optimalCount,
      (hE _ _ _ _ (hev ▸ GlobalRankEncoding.readInstance_encode _) hrk).2,
      by rw [pow_succ', show 2 ^ n * (2 * (proto.game (List.ofFn x)).optimalCount) = 2 * (2 ^ n * (proto.game (List.ofFn x)).optimalCount) by ring]; omega⟩

theorem g5_no_qp_accthr_min_rank_estimator (hW : WilliamsLowerBound) (hMIP : FeigeLovaszMIP)
    (p : Polynomial Nat) : ¬ ∃ E : ACCThrEstimator, ACCThrApproximatesMinRank p E := by
  classical
  rintro ⟨E, hE⟩
  obtain ⟨L, hL, hn⟩ := hW
  obtain ⟨proto⟩ := fixedTopology_of_feigeLovasz hMIP L hL
  obtain ⟨Cg, hC, _, _⟩ := compileGame_polytime
  obtain ⟨Pg, hP⟩ := compileProbeMinRank_polytime
  obtain ⟨pE, hpE⟩ := proto.polyEncoded
  choose atoms hatoms using fun n => isProjList_compileProbeMinRank (proto.template n) (2 ^ ((proto.template n).r + 1))
  let lenPoly : Polynomial Nat := Pg.queryClock.comp (Cg.queryClock.comp (Polynomial.C 3 * pE + Polynomial.C 3))
  apply hn
  refine no_estimator_of_projection (fun n => (proto.template n).r) (fun n => (atoms n).length)
    ⟨lenPoly, fun n => by
      let G0 := (proto.template n).instantiate (zeroTranscript n)
      have h0 : (atoms n).length = (encodeMinRank (compileProbeMinRank (compileGame G0 (2 ^ ((proto.template n).r + 1))))).length := by
        have ha := hatoms n (zeroTranscript n); dsimp only at ha; rw [ha]; simp
      rw [h0]
      have h1 := generator_output_length Pg (GlobalRankEncoding.encodeInstance (compileGame G0 (2 ^ ((proto.template n).r + 1))))
      rw [hP] at h1
      have h2 := encodeGame_length_compile_le (proto.template n) (2 ^ ((proto.template n).r + 1)) Cg hC
      have hr := template_r_le_encode G0; have he := hpE n; have hk := poly_encode_nat_two_pow ((proto.template n).r + 1)
      exact h1.trans (by simp only [lenPoly, eval_comp, eval_add, eval_mul, eval_C]; exact poly_mono Pg.queryClock (h2.trans (poly_mono Cg.queryClock (by have hr' : (proto.template n).r ≤ (encodeGame ((proto.template n).instantiate (zeroTranscript n))).length := hr; omega))))⟩
    (fun n => (atoms n).get) p E ?_ ?_
  · intro n x hl
    have hev : List.ofFn (Projection.eval (atoms n).get x) =
        encodeMinRank (compileProbeMinRank (compileGame (proto.game (List.ofFn x)) (2 ^ ((proto.template n).r + 1)))) := by
      rw [proto.matchesTemplate n x]; have ha := hatoms n x; dsimp only at ha; rw [ha]; apply List.ext_getElem (by simp); intro i _ _; simp [Projection.eval]
    have hμ := compileProbeMinRank_mu_eq_game (proto.game (List.ofFn x)) (2 ^ ((proto.template n).r + 1)) _ (proto.complete (List.ofFn x) hl)
    have hrEq : (proto.game (List.ofFn x)).r = (proto.template n).r := by rw [proto.matchesTemplate n x]; rfl
    rw [hrEq, show 2 * 2 ^ (proto.template n).r = 2 ^ ((proto.template n).r + 1) by rw [pow_succ']] at hμ
    exact (hE _ _ _ _ (hev ▸ readMinRank_encodeMinRank _) hμ).1
  · intro n x hnl
    have hev : List.ofFn (Projection.eval (atoms n).get x) =
        encodeMinRank (compileProbeMinRank (compileGame (proto.game (List.ofFn x)) (2 ^ ((proto.template n).r + 1)))) := by
      rw [proto.matchesTemplate n x]; have ha := hatoms n x; dsimp only at ha; rw [ha]; apply List.ext_getElem (by simp); intro i _ _; simp [Projection.eval]
    have hM := (proto.game (List.ofFn x)).optimalCount_spec
    have hμ := compileProbeMinRank_mu_eq_game (proto.game (List.ofFn x)) (2 ^ ((proto.template n).r + 1)) _ hM
    have hs := proto.sound (List.ofFn x) hnl _ hM
    have hrEq : (proto.game (List.ofFn x)).r = (proto.template n).r := by rw [proto.matchesTemplate n x]; rfl
    simp only [List.length_ofFn, hrEq] at hs
    exact ⟨2 * (proto.game (List.ofFn x)).optimalCount,
      (hE _ _ _ _ (hev ▸ readMinRank_encodeMinRank _) hμ).2,
      by rw [pow_succ', show 2 ^ n * (2 * (proto.game (List.ofFn x)).optimalCount) = 2 * (2 ^ n * (proto.game (List.ofFn x)).optimalCount) by ring]; omega⟩

end NPOracle.GameComplexity
