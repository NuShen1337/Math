import Theoretical.Reverse.ReverseGameUtilModel
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Machines.Circuits.UnboundedFormula
import Theoretical.Rank.ActualRankEncoding
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.ReverseGame

open ThresholdEncoding ActualRankEncoding SATQueryCertificate

/-! ### Formula evaluation & size -/

theorem remapFormula_eval {α β : Type} (f : α → β) (v : β → Bool) (p : UnboundedFormula α) :
    (remapFormula f p).eval v = p.eval (fun a => v (f a)) := by
  induction p with
  | literal _ => rfl
  | input _ => rfl
  | neg _ ih => simp only [remapFormula, UnboundedFormula.eval_neg, ih]
  | all _ ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [remapFormula, UnboundedFormula.eval_all]
    exact forall_congr' fun i => by rw [ih i]
  | any _ ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [remapFormula, UnboundedFormula.eval_any]
    exact exists_congr fun i => by rw [ih i]

@[simp] theorem remapFormula_size {α β : Type} (f : α → β) (p : UnboundedFormula α) :
    (remapFormula f p).size = p.size := by
  induction p with
  | literal _ => rfl
  | input _ => rfl
  | neg _ ih => simp only [remapFormula, UnboundedFormula.size_neg, ih]
  | all _ ih | any _ ih =>
    simp only [remapFormula, UnboundedFormula.size]
    congr 2; apply List.map_congr_left; intro i _; exact ih i

theorem encodeFormula_remap_val {m k : Nat} (f : Fin m → Fin k) (p : UnboundedFormula (Fin m))
    (hf : ∀ i, (f i).val = i.val) :
    encodeFormula (remapFormula f p) = encodeFormula p := by
  induction p with
  | literal _ => rfl
  | input i => simp only [remapFormula, encodeFormula, hf]
  | neg _ ih => simp only [remapFormula, encodeFormula, ih]
  | all _ ih | any _ ih =>
    simp only [encodeFormula, remapFormula]
    congr 2; funext i; exact ih i

@[simp] theorem formulaImplies_eval {α : Type} (p q : UnboundedFormula α) (v : α → Bool) :
    (formulaImplies p q).eval v = (!(p.eval v) || q.eval v) := by
  simp [formulaImplies]

@[simp] theorem formulaImplies_size {α : Type} (p q : UnboundedFormula α) :
    (formulaImplies p q).size = 2 + p.size + q.size := by
  simp [formulaImplies]; omega

theorem formulaWordLt_eval {α : Type} {n : Nat} (a b : Fin n → UnboundedFormula α) (v : α → Bool) :
    (formulaWordLt a b).eval v = true ↔
      binaryValue (fun i => (a i).eval v) < binaryValue (fun i => (b i).eval v) := by
  simp only [formulaWordLt, UnboundedFormula.eval_any, UnboundedFormula.eval_both,
    UnboundedFormula.eval_neg, UnboundedFormula.eval_all, Bool.and_eq_true, Bool.not_eq_true']
  have hiff : ∀ i : Fin n,
      (∀ j : Fin n, (if j < i then UnboundedFormula.agree (a j) (b j) else .literal true).eval v = true) ↔
        ∀ j : Fin n, j < i → (a j).eval v = (b j).eval v := by
    intro i
    refine forall_congr' fun j => ?_
    by_cases hj : j < i
    · simp [hj]
    · simp [hj]
  simp only [hiff]
  constructor
  · rintro ⟨i, ⟨ha, hb⟩, hpre⟩
    exact binary_rises ha hb (prefix_congr hpre)
  · intro hlt
    have hne : (fun i => (a i).eval v) ≠ (fun i => (b i).eval v) :=
      fun he => Nat.ne_of_lt hlt (congrArg binaryValue he)
    obtain ⟨i, hi, hp⟩ := first_disagreement hne
    have ha : (a i).eval v = false := by
      cases hx : (a i).eval v
      · rfl
      · have hy : (b i).eval v = false := Bool.eq_false_iff.mpr fun hy => hi (hx.trans hy.symm)
        exact (Nat.not_lt_of_ge (binary_rises hy hx hp.symm).le hlt).elim
    have hb : (b i).eval v = true := by
      cases hy : (b i).eval v
      · exact (hi (ha.trans hy.symm)).elim
      · rfl
    exact ⟨i, ⟨ha, hb⟩, fun j hj => earlier_agree hp j hj⟩

theorem formulaWordLt_size {α : Type} {n : Nat} (a b : Fin n → UnboundedFormula α) (s : Nat)
    (ha : ∀ i, (a i).size ≤ s) (hb : ∀ i, (b i).size ≤ s) :
    (formulaWordLt a b).size ≤ 1 + n * (4 + 2 * s + n * (5 + 4 * s)) := by
  apply UnboundedFormula.size_any_le
  intro i
  have hp : (UnboundedFormula.all (fun j : Fin n =>
      if j < i then UnboundedFormula.agree (a j) (b j) else .literal true)).size ≤
      1 + n * (5 + 4 * s) := by
    apply UnboundedFormula.size_all_le
    intro j
    split
    · rw [UnboundedFormula.size_agree]; have := ha j; have := hb j; omega
    · simp; omega
  have hai := ha i; have hbi := hb i
  simp only [UnboundedFormula.size_both, UnboundedFormula.size_neg]
  omega

theorem formulaWordEq_eval {α : Type} {n : Nat} (a b : Fin n → UnboundedFormula α) (v : α → Bool) :
    (formulaWordEq a b).eval v = true ↔
      ∀ i : Fin n, (a i).eval v = (b i).eval v := by
  simp [formulaWordEq]

theorem formulaWordEq_size {α : Type} {n : Nat} (a b : Fin n → UnboundedFormula α) (s : Nat)
    (ha : ∀ i, (a i).size ≤ s) (hb : ∀ i, (b i).size ≤ s) :
    (formulaWordEq a b).size ≤ 1 + n * (5 + 4 * s) := by
  apply UnboundedFormula.size_all_le
  intro i
  rw [UnboundedFormula.size_agree]; have := ha i; have := hb i; omega

/-! ### `CircuitBody` evaluation, size, and wire encodings -/

namespace CircuitBody

variable {n : Nat}

theorem finish_eval (B : CircuitBody n) (out : Fin (n + B.gateCount)) (x : Transcript n) :
    (B.finish out).eval x = B.evalAll x out := by
  unfold BooleanCircuit.eval finish evalAll
  have h : ∀ (k : Nat) (hk : k ≤ B.gateCount),
      BooleanCircuit.values ⟨B.gateCount, B.gate, out⟩ x k hk = B.values x k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [BooleanCircuit.values, values, ih (Nat.le_of_succ_le hk)]
  rw [h]

@[simp] theorem finish_gateCount (B : CircuitBody n) (out : Fin (n + B.gateCount)) :
    (B.finish out).gateCount = B.gateCount := rfl

@[simp] theorem finish_formulaNodes (B : CircuitBody n) (out : Fin (n + B.gateCount)) :
    (B.finish out).formulaNodes = B.formulaNodes := rfl

theorem evalAll_runs (B : CircuitBody n) (x : Transcript n) :
    (∀ i : Fin n, B.evalAll x (i.castAdd B.gateCount) = x i) ∧
    (∀ i : Fin B.gateCount,
      B.evalAll x (i.natAdd n) = (B.gate i).eval (fun j => B.evalAll x ⟨j.val, by omega⟩)) := by
  have hagree : ∀ {k l : Nat} (hkl : k ≤ l) (hl : l ≤ B.gateCount) (i : Fin (n + k)),
      B.values x l hl (i.castLE (Nat.add_le_add_left hkl n)) = B.values x k (hkl.trans hl) i := by
    intro k l
    induction l generalizing k with
    | zero =>
      intro hkl _ i; obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkl; rfl
    | succ l ih =>
      intro hkl hl i
      by_cases h : k ≤ l
      · have hi : i.castLE (Nat.add_le_add_left hkl n) =
            (i.castLE (Nat.add_le_add_left h n)).castSucc := Fin.ext rfl
        rw [hi, values]
        exact (Fin.snoc_castSucc (α := fun _ => Bool) _ _ _).trans (ih h (Nat.le_of_succ_le hl) i)
      · obtain rfl : k = l + 1 := by omega
        rfl
  constructor
  · intro i; exact hagree (Nat.zero_le _) (Nat.le_refl _) i
  · intro i
    calc B.evalAll x (i.natAdd n)
        = B.values x (i.val + 1) i.isLt (Fin.last (n + i.val)) :=
          hagree i.isLt (Nat.le_refl _) (Fin.last (n + i.val))
      _ = (B.gate i).eval (B.values x i.val i.isLt.le) := Fin.snoc_last _ _
      _ = _ := by
          apply congrArg (B.gate i).eval; funext j
          exact (hagree i.isLt.le (Nat.le_refl _) j).symm

theorem evalAll_unique (B : CircuitBody n) (x : Transcript n) {v : Transcript (n + B.gateCount)}
    (hin : ∀ i : Fin n, v (i.castAdd B.gateCount) = x i)
    (hgate : ∀ i : Fin B.gateCount,
      v (i.natAdd n) = (B.gate i).eval (fun j => v ⟨j.val, by omega⟩)) :
    B.evalAll x = v := by
  have h := evalAll_runs B x
  have he (j : Nat) : ∀ hj : j < n + B.gateCount, B.evalAll x ⟨j, hj⟩ = v ⟨j, hj⟩ := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hlt : j < n
      · exact (h.1 ⟨j, hlt⟩).trans (hin ⟨j, hlt⟩).symm
      · let i : Fin B.gateCount := ⟨j - n, by omega⟩
        have hi : i.natAdd n = ⟨j, hj⟩ := Fin.ext (by dsimp [i]; omega)
        rw [← hi, h.2 i, hgate i]
        apply congrArg (B.gate i).eval; funext r
        have hr := r.isLt
        dsimp [i] at hr
        exact ih r.val (by omega) _
  exact funext fun j => he j.val j.isLt

theorem values_prefix_agree (B₁ B₂ : CircuitBody n) (hle : B₁.gateCount ≤ B₂.gateCount)
    (hg : ∀ (i : Nat) (h1 : i < B₁.gateCount) (h2 : i < B₂.gateCount),
      B₂.gate ⟨i, h2⟩ = B₁.gate ⟨i, h1⟩)
    (x : Transcript n) (w : Fin (n + B₁.gateCount)) :
    B₂.evalAll x (w.castLE (Nat.add_le_add_left hle n)) = B₁.evalAll x w := by
  let v : Transcript (n + B₁.gateCount) := fun i => B₂.evalAll x (i.castLE (Nat.add_le_add_left hle n))
  have h2 := evalAll_runs B₂ x
  have heq := evalAll_unique B₁ x (v := v)
    (fun i => h2.1 i)
    (fun i => by
      have hi2 : i.val < B₂.gateCount := i.isLt.trans_le hle
      have := h2.2 ⟨i.val, hi2⟩
      rw [hg i.val i.isLt hi2] at this
      exact this)
  exact (congrFun heq w).symm

@[simp] theorem empty_gateCount (n : Nat) : (empty n).gateCount = 0 := rfl
@[simp] theorem empty_formulaNodes (n : Nat) : (empty n).formulaNodes = 0 := rfl
@[simp] theorem empty_evalAll (x : Transcript n) (i : Fin n) : (empty n).evalAll x i = x i := rfl

@[simp] theorem push_gateCount (B : CircuitBody n) (p : UnboundedFormula (Fin (n + B.gateCount))) :
    (B.push p).gateCount = B.gateCount + 1 := rfl

theorem push_formulaNodes (B : CircuitBody n) (p : UnboundedFormula (Fin (n + B.gateCount))) :
    (B.push p).formulaNodes = B.formulaNodes + p.size := by
  unfold formulaNodes push
  rw [List.finRange_succ_last, List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def, Fin.val_castSucc, Fin.isLt, dite_true,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Fin.val_last, lt_irrefl, dite_false, remapFormula_size, Fin.eta]

theorem push_eval_old (B : CircuitBody n) (p : UnboundedFormula (Fin (n + B.gateCount)))
    (x : Transcript n) (w : Fin (n + B.gateCount)) :
    (B.push p).evalAll x w.castSucc = B.evalAll x w :=
  values_prefix_agree B (B.push p) (Nat.le_succ _)
    (fun i h1 _ => by simp [push, h1]) x w

theorem push_eval_last (B : CircuitBody n) (p : UnboundedFormula (Fin (n + B.gateCount)))
    (x : Transcript n) :
    (B.push p).evalAll x (B.lastWire p) = p.eval (B.evalAll x) := by
  have h := (evalAll_runs (B.push p) x).2 (Fin.last B.gateCount)
  have h1 : (B.push p).evalAll x (B.lastWire p) =
      (B.push p).evalAll x (Fin.natAdd n (Fin.last B.gateCount : Fin (B.push p).gateCount)) :=
    congrArg _ (Fin.ext rfl)
  rw [h1, h]
  simp only [push, Fin.val_last, lt_irrefl, dite_false, remapFormula_eval]
  apply congrArg p.eval; funext j
  exact push_eval_old B p x j

@[simp] theorem embed_gateCount (B : CircuitBody n) {m : Nat} (sub : BooleanCircuit m)
    (arg : Fin m → Fin (n + B.gateCount)) :
    (B.embed sub arg).gateCount = B.gateCount + sub.gateCount := rfl

private theorem list_finRange_add (a b : Nat) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
      List.getElem_map]
    split
    · rfl
    · rename_i h; ext; dsimp; omega

theorem embed_formulaNodes (B : CircuitBody n) {m : Nat} (sub : BooleanCircuit m)
    (arg : Fin m → Fin (n + B.gateCount)) :
    (B.embed sub arg).formulaNodes = B.formulaNodes + sub.formulaNodes := by
  unfold formulaNodes BooleanCircuit.formulaNodes embed
  dsimp only
  rw [list_finRange_add, List.map_append, List.sum_append]
  congr 1
  · simp [List.map_map, Function.comp_def]
  · simp only [List.map_map, Function.comp_def, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right _ _),
      dite_false, remapFormula_size]
    have hidx (i : Fin sub.gateCount) : (⟨B.gateCount + i.val - B.gateCount, by omega⟩ : Fin sub.gateCount) = i :=
      Fin.ext (by dsimp; omega)
    have hfn : (fun i : Fin sub.gateCount => (sub.gate ⟨B.gateCount + i.val - B.gateCount, by omega⟩).size) =
        fun i => (sub.gate i).size := funext fun i => by
      have : ∀ (a b : Fin sub.gateCount), a = b → (sub.gate a).size = (sub.gate b).size := by
        rintro a _ rfl; rfl
      exact this _ _ (hidx i)
    exact congrArg List.sum (congrFun (congrArg List.map hfn) _)

theorem embed_eval_old (B : CircuitBody n) {m : Nat} (sub : BooleanCircuit m)
    (arg : Fin m → Fin (n + B.gateCount)) (x : Transcript n) (w : Fin (n + B.gateCount)) :
    (B.embed sub arg).evalAll x (Fin.cast (Nat.add_assoc _ _ _) (w.castAdd sub.gateCount)) =
      B.evalAll x w :=
  values_prefix_agree B (B.embed sub arg) (Nat.le_add_right _ _)
    (fun i h1 _ => by simp [embed, h1]) x w

theorem embed_eval_wire (B : CircuitBody n) {m : Nat} (sub : BooleanCircuit m)
    (arg : Fin m → Fin (n + B.gateCount)) (x : Transcript n) (w : Fin (m + sub.gateCount)) :
    (B.embed sub arg).evalAll x (Fin.cast (Nat.add_assoc _ _ _) (embedWire arg w)) =
      sub.values (fun j => B.evalAll x (arg j)) sub.gateCount (Nat.le_refl _) w := by
  let v : Transcript (m + sub.gateCount) := fun w =>
    (B.embed sub arg).evalAll x (Fin.cast (Nat.add_assoc _ _ _) (embedWire arg w))
  have hr : sub.Runs (fun j => B.evalAll x (arg j)) v := by
    constructor
    · intro j
      simp only [v, embedWire, Fin.val_castAdd, j.isLt, dite_true, Fin.eta]
      exact embed_eval_old B sub arg x (arg j)
    · intro j
      have h2 := (evalAll_runs (B.embed sub arg) x).2
        (j.natAdd B.gateCount : Fin (B.embed sub arg).gateCount)
      let wi : Fin (n + (B.embed sub arg).gateCount) :=
        Fin.cast (Nat.add_assoc n B.gateCount sub.gateCount) (embedWire arg (j.natAdd m))
      let wj : Fin (n + (B.embed sub arg).gateCount) :=
        (j.natAdd B.gateCount : Fin (B.embed sub arg).gateCount).natAdd n
      have hval : wi.val = wj.val := by
        dsimp [wi, wj, embedWire, Fin.cast, Fin.natAdd]
        rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
        change n + B.gateCount + (m + j.val - m) = n + (B.gateCount + j.val); omega
      refine (congrArg ((B.embed sub arg).evalAll x) (Fin.ext hval)).trans (h2.trans ?_)
      have hgate : (B.embed sub arg).gate (j.natAdd B.gateCount) =
          remapFormula (fun w => Fin.cast (by dsimp; omega) (embedWire arg w)) (sub.gate j) := by
        simp only [embed, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right _ _), dite_false]
        have aux : ∀ (a : Fin sub.gateCount) (ha : n + B.gateCount + a.val = n + (B.gateCount + j.val)),
            a = j →
            remapFormula (fun w => Fin.cast ha (embedWire arg w)) (sub.gate a) =
            remapFormula (fun w => Fin.cast (by omega) (embedWire arg w)) (sub.gate j) := by
          rintro a _ rfl; rfl
        exact aux ⟨B.gateCount + j.val - B.gateCount, by omega⟩ _ (Fin.ext (Nat.add_sub_cancel_left _ _))
      rw [hgate, remapFormula_eval]
      apply congrArg (fun u => (sub.gate j).eval u); funext r
      congr 1; ext; dsimp [embedWire]; split <;> rfl
  exact (congrFun (BooleanCircuit.runs_unique sub _ (BooleanCircuit.values_run sub _) hr) w).symm

theorem embed_eval_out (B : CircuitBody n) {m : Nat} (sub : BooleanCircuit m)
    (arg : Fin m → Fin (n + B.gateCount)) (x : Transcript n) :
    (B.embed sub arg).evalAll x (B.embedOut sub arg) = sub.eval (fun j => B.evalAll x (arg j)) :=
  embed_eval_wire B sub arg x sub.output

/-! ### `embedFamily` semantics and size -/

theorem prefixSum_eq_sum {k : Nat} (f : Fin k → Nat) :
    prefixSum (fun r => if h : r < k then f ⟨r, h⟩ else 0) k = ((List.finRange k).map f).sum := by
  suffices ∀ (r : Nat) (hr : r ≤ k),
      prefixSum (fun t => if h : t < k then f ⟨t, h⟩ else 0) r =
        (((List.finRange k).take r).map f).sum by
    have h := this k (Nat.le_refl k)
    rwa [List.take_of_length_le (by simp)] at h
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hlt : r < k := hr
    rw [prefixSum, ih (Nat.le_of_succ_le hr), List.take_succ_eq_append_getElem (by simp; exact hlt),
      List.map_append, List.sum_append]
    simp [hlt]

theorem embedFamily_gateCount (B : CircuitBody n) {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i))
    (arg : (i : Fin k) → Fin (m i) → Fin (n + B.gateCount)) :
    (B.embedFamily sub arg).gateCount =
      B.gateCount + ((List.finRange k).map fun i => (sub i).gateCount).sum := by
  rw [embedFamily, (B.embedFamilyAux sub arg).property, prefixSum_eq_sum (fun i => (sub i).gateCount)]

theorem embedFamily_formulaNodes (B : CircuitBody n) : ∀ {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i))
    (arg : (i : Fin k) → Fin (m i) → Fin (n + B.gateCount)),
    (B.embedFamily sub arg).formulaNodes =
      B.formulaNodes + ((List.finRange k).map fun i => (sub i).formulaNodes).sum
  | 0, _, _, _ => by simp [embedFamily, embedFamilyAux]
  | k + 1, _, sub, arg => by
    change ((B.embedFamilyAux (fun i : Fin k => sub i.castSucc) (fun i => arg i.castSucc)).val.embed
      (sub (Fin.last k)) _).formulaNodes = _
    rw [embed_formulaNodes]
    have ih := embedFamily_formulaNodes B (fun i : Fin k => sub i.castSucc) (fun i => arg i.castSucc)
    unfold embedFamily at ih
    rw [ih, List.finRange_succ_last, List.map_append, List.sum_append, Nat.add_assoc]
    simp [List.map_map, Function.comp_def]

private theorem embedFamily_gates_agree (B : CircuitBody n) : ∀ {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i))
    (arg : (i : Fin k) → Fin (m i) → Fin (n + B.gateCount))
    (i : Nat) (h1 : i < B.gateCount) (h2 : i < (B.embedFamily sub arg).gateCount),
    (B.embedFamily sub arg).gate ⟨i, h2⟩ = B.gate ⟨i, h1⟩
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, sub, arg, i, h1, h2 => by
    have hprev := (B.embedFamilyAux (fun i : Fin k => sub i.castSucc) (fun i => arg i.castSucc)).property
    have hi : i < (B.embedFamily (fun i : Fin k => sub i.castSucc) (fun i => arg i.castSucc)).gateCount := by
      change i < (B.embedFamilyAux _ _).val.gateCount; omega
    change ((B.embedFamily _ _).embed (sub (Fin.last k)) _).gate ⟨i, h2⟩ = _
    simp only [embed, hi, dite_true]
    exact embedFamily_gates_agree B _ _ i h1 hi

theorem embedFamily_eval_old (B : CircuitBody n) {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i))
    (arg : (i : Fin k) → Fin (m i) → Fin (n + B.gateCount))
    (x : Transcript n) (w : Fin (n + B.gateCount)) :
    (B.embedFamily sub arg).evalAll x ⟨w.val, by
      have := w.isLt; rw [embedFamily_gateCount]; omega⟩ = B.evalAll x w :=
  values_prefix_agree B (B.embedFamily sub arg) (by rw [embedFamily_gateCount]; omega)
    (embedFamily_gates_agree B sub arg) x w

theorem embedFamily_eval_out (B : CircuitBody n) : ∀ {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i))
    (arg : (i : Fin k) → Fin (m i) → Fin (n + B.gateCount))
    (x : Transcript n) (i : Fin k),
    (B.embedFamily sub arg).evalAll x (B.embedFamilyOut sub arg i) =
      (sub i).eval (fun j => B.evalAll x (arg i j))
  | 0, _, _, _, _, i => Fin.elim0 i
  | k + 1, _, sub, arg, x, i => by
    let B' := B.embedFamily (fun r : Fin k => sub r.castSucc) (fun r => arg r.castSucc)
    have hle : n + B.gateCount ≤ n + B'.gateCount := by
      rw [show B'.gateCount = _ from (B.embedFamilyAux _ _).property]; omega
    induction i using Fin.lastCases with
    | last =>
      have hpre : B.embedFamilyOffset sub k = n + B'.gateCount := by
        unfold embedFamilyOffset
        change _ = n + (B.embedFamilyAux _ _).val.gateCount
        rw [(B.embedFamilyAux _ _).property, Nat.add_assoc]; congr 2
        have aux : ∀ r, r ≤ k →
            prefixSum (fun t => if h : t < k + 1 then (sub ⟨t, h⟩).gateCount else 0) r =
            prefixSum (fun t => if h : t < k then (sub (⟨t, h⟩ : Fin k).castSucc).gateCount else 0) r := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r ih =>
            intro hr
            have h1 : r < k := hr; have h2 : r < k + 1 := Nat.lt_succ_of_lt hr
            simp only [prefixSum, h1, h2, dite_true, Fin.castSucc_mk]
            exact congrArg (· + (sub ⟨r, h2⟩).gateCount) (ih (Nat.le_of_succ_le hr))
        exact aux k (Nat.le_refl k)
      have harg_eval : (B.embedFamily sub arg).evalAll x (B.embedFamilyOut sub arg (Fin.last k)) =
          (B'.embed (sub (Fin.last k)) (fun w => (arg (Fin.last k) w).castLE hle)).evalAll x
            (B'.embedOut (sub (Fin.last k)) (fun w => (arg (Fin.last k) w).castLE hle)) := by
        change (B'.embed (sub (Fin.last k)) _).evalAll x _ = _
        apply congrArg; ext
        simp only [embedFamilyOut, Fin.val_last, embedOut, embedWire]
        split
        · rfl
        · dsimp only [Fin.cast]; omega
      have h1 := embed_eval_out B' (sub (Fin.last k)) (fun w => (arg (Fin.last k) w).castLE hle) x
      rw [harg_eval, h1]
      apply congrArg (sub (Fin.last k)).eval; funext j
      exact embedFamily_eval_old B _ _ x (arg (Fin.last k) j)
    | cast r =>
      have hpre : B.embedFamilyOffset sub r.val =
          B.embedFamilyOffset (fun t : Fin k => sub t.castSucc) r.val := by
        unfold embedFamilyOffset; congr 1
        have aux : ∀ t, t ≤ r.val →
            prefixSum (fun u => if h : u < k + 1 then (sub ⟨u, h⟩).gateCount else 0) t =
            prefixSum (fun u => if h : u < k then (sub (⟨u, h⟩ : Fin k).castSucc).gateCount else 0) t := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t ih =>
            intro ht
            have h1 : t < k := Nat.lt_of_lt_of_le ht (Nat.le_of_lt r.isLt)
            have h2 : t < k + 1 := Nat.lt_succ_of_lt h1
            simp only [prefixSum, h1, h2, dite_true, Fin.castSucc_mk]
            exact congrArg (· + (sub ⟨t, h2⟩).gateCount) (ih (Nat.le_of_succ_le ht))
        exact aux r.val (Nat.le_refl _)
      let w0 : Fin (n + B'.gateCount) :=
        B.embedFamilyOut (fun t : Fin k => sub t.castSucc) (fun t => arg t.castSucc) r
      have hold := embed_eval_old B' (sub (Fin.last k)) (fun w => (arg (Fin.last k) w).castLE hle) x w0
      have harg_eval : (B.embedFamily sub arg).evalAll x (B.embedFamilyOut sub arg r.castSucc) =
          (B'.embed (sub (Fin.last k)) (fun w => (arg (Fin.last k) w).castLE hle)).evalAll x
            (Fin.cast (Nat.add_assoc n B'.gateCount (sub (Fin.last k)).gateCount)
              (w0.castAdd (sub (Fin.last k)).gateCount)) := by
        change (B'.embed (sub (Fin.last k)) _).evalAll x _ = _
        apply congrArg; ext
        simp only [embedFamilyOut, w0, Fin.val_castSucc]
        split
        · rfl
        · dsimp only [Fin.cast, Fin.castAdd, Fin.castLE]; omega
      rw [harg_eval, hold]
      exact embedFamily_eval_out B _ _ x r

/-! ### Encoding concatenation & `remapStream` correctness -/

theorem encodeFields_push (B : CircuitBody n) (p : UnboundedFormula (Fin (n + B.gateCount))) :
    encodeFields (fun i => encodeFormula ((B.push p).gate i)) =
      encodeFields (fun i => encodeFormula (B.gate i)) ++ encodeFormula p := by
  unfold encodeFields push
  rw [List.finRange_succ_last, List.flatMap_append]
  simp only [List.flatMap_map, Fin.val_castSucc, Fin.isLt, dite_true, Fin.eta,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_last, lt_irrefl, dite_false]
  congr 1
  exact encodeFormula_remap_val _ _ (fun _ => rfl)

private theorem remapStreamAux_append (f : Nat → Nat) : ∀ (t : Nat) (rem acc pre : List Bool),
    remapStreamAux f t (rem, pre ++ acc) =
      let r := remapStreamAux f t (rem, acc)
      (r.1, pre ++ r.2)
  | 0, _, _, _ => rfl
  | t + 1, rem, acc, pre => by
    have hstep : remapStep f rem (pre ++ acc) =
        ((remapStep f rem acc).1, pre ++ (remapStep f rem acc).2) := by
      unfold remapStep
      rcases rem with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨b, rest⟩⟩⟩ <;> simp
      · cases b <;> simp
        cases readUnary rest <;> simp
      · cases readUnary rest <;> simp
    simp only [remapStreamAux, hstep, remapStreamAux_append f t]

private theorem remapStreamAux_nil (f : Nat → Nat) (t : Nat) (acc : List Bool) :
    remapStreamAux f t ([], acc) = ([], acc) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private theorem remapStreamAux_add (f : Nat → Nat) (a b : Nat) (st : List Bool × List Bool) :
    remapStreamAux f (a + b) st = remapStreamAux f b (remapStreamAux f a st) := by
  induction a generalizing st with
  | zero => simp [remapStreamAux]
  | succ a ih => rw [Nat.succ_add]; exact ih _

private theorem remapStreamAux_formula {m k : Nat} (f : Nat → Nat) (g : Fin m → Fin k)
    (hfg : ∀ i : Fin m, (g i).val = f i.val) (p : UnboundedFormula (Fin m)) (tail : List Bool) :
    remapStreamAux f p.size (encodeFormula p ++ tail, []) =
      (tail, encodeFormula (remapFormula g p)) := by
  induction p generalizing tail with
  | literal _ => rfl
  | input i =>
    simp only [UnboundedFormula.size, encodeFormula, remapFormula, remapStreamAux, remapStep,
      List.cons_append, List.nil_append, readUnary_encode, hfg i]
  | neg _ ih =>
    simp only [UnboundedFormula.size, Nat.add_comm 1, remapStreamAux, remapStep,
      encodeFormula, remapFormula, List.cons_append, List.nil_append]
    rw [show [false, true, true] = [false, true, true] ++ [] from rfl,
      remapStreamAux_append, ih tail]
    rfl
  | all args ih | any args ih =>
    rename_i arity
    simp only [UnboundedFormula.size, Nat.add_comm 1, remapStreamAux, remapStep,
      encodeFormula, remapFormula, List.cons_append, List.append_assoc, readUnary_encode,
      List.nil_append]
    have hlist : ∀ (xs : List (Fin arity)),
        remapStreamAux f ((xs.map fun i => (args i).size).sum)
          (xs.flatMap (fun i => encodeFormula (args i)) ++ tail, []) =
        (tail, xs.flatMap (fun i => encodeFormula (remapFormula g (args i)))) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons i xs ixs =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.append_assoc,
          remapStreamAux_add, ih i]
        rw [← List.append_nil (encodeFormula (remapFormula g (args i))),
          remapStreamAux_append, ixs]
        simp
    have hpre : ∀ (tag : List Bool),
        remapStreamAux f ((List.finRange arity).map (fun i => (args i).size) |>.sum)
          ((List.finRange arity).flatMap (fun i => encodeFormula (args i)) ++ tail, tag) =
        (tail, tag ++ (List.finRange arity).flatMap (fun i => encodeFormula (remapFormula g (args i)))) := by
      intro tag
      have := remapStreamAux_append f ((List.finRange arity).map (fun i => (args i).size) |>.sum)
        ((List.finRange arity).flatMap (fun i => encodeFormula (args i)) ++ tail) [] tag
      rw [List.append_nil, hlist] at this
      exact this
    rw [hpre]
    simp

theorem remapStream_formulaList (f : Nat → Nat) {c : Nat} {ar ar' : Fin c → Nat}
    (ps : ∀ i : Fin c, UnboundedFormula (Fin (ar i)))
    (qs : ∀ i : Fin c, UnboundedFormula (Fin (ar' i)))
    (h : ∀ i, ∃ g : Fin (ar i) → Fin (ar' i), (∀ w, (g w).val = f w.val) ∧ qs i = remapFormula g (ps i)) :
    remapStream f (encodeFields (fun i => encodeFormula (ps i))) =
      encodeFields (fun i => encodeFormula (qs i)) := by
  have haux : ∀ (xs : List (Fin c)) (tail : List Bool),
      remapStreamAux f ((xs.map fun i => (ps i).size).sum)
        (xs.flatMap (fun i => encodeFormula (ps i)) ++ tail, []) =
      (tail, xs.flatMap (fun i => encodeFormula (qs i))) := by
    intro xs tail
    induction xs with
    | nil => rfl
    | cons i xs ixs =>
      obtain ⟨g, hfg, hq⟩ := h i
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.append_assoc,
        remapStreamAux_add, remapStreamAux_formula f g hfg (ps i)]
      rw [← hq, show remapStreamAux f ((xs.map fun i => (ps i).size).sum)
            (xs.flatMap (fun i => encodeFormula (ps i)) ++ tail, encodeFormula (qs i)) =
          remapStreamAux f ((xs.map fun i => (ps i).size).sum)
            (xs.flatMap (fun i => encodeFormula (ps i)) ++ tail, encodeFormula (qs i) ++ []) from by simp,
        remapStreamAux_append, ixs]
  have hle : ∀ (xs : List (Fin c)),
      (xs.map fun i => (ps i).size).sum ≤ (xs.flatMap fun i => encodeFormula (ps i)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
      have := (formula_lengths (ps i)).1; omega
  unfold remapStream encodeFields
  set xs := List.finRange c
  rw [← Nat.add_sub_cancel' (hle xs), remapStreamAux_add]
  have h1 := haux xs []
  rw [List.append_nil] at h1
  rw [h1, remapStreamAux_nil]

theorem encodeFields_embed (B : CircuitBody n) {m : Nat} (sub : BooleanCircuit m)
    (arg : Fin m → Fin (n + B.gateCount)) :
    encodeFields (fun i => encodeFormula ((B.embed sub arg).gate i)) =
      encodeFields (fun i => encodeFormula (B.gate i)) ++
      remapStream (fun w => if h : w < m then (arg ⟨w, h⟩).val else n + B.gateCount + (w - m))
        (encodeFields (fun j => encodeFormula (sub.gate j))) := by
  unfold encodeFields embed
  dsimp only
  rw [list_finRange_add, List.flatMap_append]
  congr 1
  · simp [List.flatMap_map]
  · simp only [List.flatMap_map, Fin.val_natAdd,
      Nat.not_lt.mpr (Nat.le_add_right _ _), dite_false]
    let f : Nat → Nat := fun w => if h : w < m then (arg ⟨w, h⟩).val else n + B.gateCount + (w - m)
    have hrem : ∀ (a b : Fin sub.gateCount) (ha : n + B.gateCount + a.val = n + (B.gateCount + b.val)),
        a = b →
        encodeFormula (remapFormula (fun w => Fin.cast ha (embedWire arg w)) (sub.gate a)) =
        encodeFormula (remapFormula (fun w => Fin.cast (Nat.add_assoc n B.gateCount b.val) (embedWire arg w)) (sub.gate b)) := by
      rintro a _ _ rfl; rfl
    refine Eq.trans ?_ (remapStream_formulaList f sub.gate
      (fun x => remapFormula (fun w => Fin.cast (Nat.add_assoc n B.gateCount x.val) (embedWire arg w)) (sub.gate x))
      fun x => ⟨fun w => Fin.cast (Nat.add_assoc n B.gateCount x.val) (embedWire arg w),
        fun w => by simp only [f, Fin.val_cast, embedWire]; split <;> rfl, rfl⟩).symm
    apply List.flatMap_congr; intro x _
    exact hrem ⟨B.gateCount + x.val - B.gateCount, by omega⟩ x _
      (Fin.ext (Nat.add_sub_cancel_left B.gateCount x.val))

theorem encodeFields_embedFamily (B : CircuitBody n) : ∀ {k : Nat} {m : Fin k → Nat}
    (sub : (i : Fin k) → BooleanCircuit (m i))
    (arg : (i : Fin k) → Fin (m i) → Fin (n + B.gateCount)),
    encodeFields (fun i => encodeFormula ((B.embedFamily sub arg).gate i)) =
      encodeFields (fun i => encodeFormula (B.gate i)) ++
      (List.finRange k).flatMap fun r =>
        remapStream (fun w => if h : w < m r then (arg r ⟨w, h⟩).val else B.embedFamilyOffset sub r.val + (w - m r))
          (encodeFields (fun j => encodeFormula ((sub r).gate j)))
  | 0, _, _, _ => by simp [embedFamily, embedFamilyAux]
  | k + 1, _, sub, arg => by
    let sub' := fun i : Fin k => sub i.castSucc
    let arg' := fun i : Fin k => arg i.castSucc
    have hpre : ∀ (r : Nat), r ≤ k →
        B.embedFamilyOffset sub' r = B.embedFamilyOffset sub r := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have h1 : r < k := hr; have h2 : r < k + 1 := Nat.lt_succ_of_lt hr
        have hih := ih (Nat.le_of_succ_le hr)
        dsimp only [embedFamilyOffset] at hih ⊢
        have hps : prefixSum (fun t => if h : t < k then (sub' ⟨t, h⟩).gateCount else 0) r =
            prefixSum (fun t => if h : t < k + 1 then (sub ⟨t, h⟩).gateCount else 0) r :=
          Nat.add_left_cancel hih
        simp only [prefixSum, h1, h2, dite_true]
        rw [hps]; rfl
    have hoff : n + (B.embedFamily sub' arg').gateCount = B.embedFamilyOffset sub k := by
      rw [← hpre k (Nat.le_refl k), embedFamilyOffset, embedFamily, (B.embedFamilyAux _ _).property,
        Nat.add_assoc]
    have hle : n + B.gateCount ≤ n + (B.embedFamily sub' arg').gateCount := by
      change _ ≤ n + (B.embedFamilyAux _ _).val.gateCount
      rw [(B.embedFamilyAux _ _).property]; omega
    have hstep := encodeFields_embed (B.embedFamily sub' arg') (sub (Fin.last k))
      (fun w => (arg (Fin.last k) w).castLE hle)
    refine hstep.trans ?_
    rw [encodeFields_embedFamily B sub' arg', List.finRange_succ_last,
      List.flatMap_append, List.append_assoc]
    congr 2
    · rw [List.flatMap_map]
      apply List.flatMap_congr; intro r _
      dsimp [Function.comp_def, sub', arg']
      rw [hpre r.val (Nat.le_of_lt r.isLt)]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_castLE, Fin.val_last, hoff]

end CircuitBody

/-! ### Frame & big-endian helper lemmas -/

theorem readUnary_eq_append {bits tail : List Bool} {n : Nat}
    (h : readUnary bits = some (n, tail)) : bits = unary n ++ tail := by
  induction bits generalizing n with
  | nil => cases h
  | cons b bits ih =>
    cases b with
    | false =>
      simp only [readUnary, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    | true =>
      cases ht : readUnary bits with
      | none => simp [readUnary, ht] at h
      | some p =>
        simp only [readUnary, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [unary, List.replicate_succ, ih ht]

@[simp] theorem readFrame_encode (a b : List Bool) : readFrame (frame a b) = some (a, b) := by
  simp only [readFrame, frame, List.append_assoc, readUnary_encode, bind, Option.bind_some,
    show a.length ≤ (a ++ b).length by simp, ite_true, List.take_left, List.drop_append_length]

theorem readFrame_eq_some {bits a b : List Bool} (h : readFrame bits = some (a, b)) :
    bits = frame a b := by
  unfold readFrame at h
  cases hu : readUnary bits with
  | none => simp [hu] at h
  | some p =>
    obtain ⟨len, rest⟩ := p
    simp only [hu, bind, Option.bind_some] at h
    split at h
    · rename_i hle
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [frame, readUnary_eq_append hu, List.length_take_of_le hle, List.append_assoc]
    · cases h

theorem readFrameList_table (xs : List (List Bool)) (tail : List Bool) :
    readFrameList xs.length (xs.flatMap (fun w => frame w []) ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, frame, List.append_nil,
      readFrameList]
    have hf : readFrame (unary x.length ++ (x ++ (xs.flatMap (fun w => unary w.length ++ w) ++ tail))) =
        some (x, xs.flatMap (fun w => unary w.length ++ w) ++ tail) := by
      simpa [frame, List.append_assoc] using readFrame_encode x (xs.flatMap (fun w => frame w []) ++ tail)
    rw [hf]
    simp only [bind, Option.bind_some]
    rw [show readFrameList xs.length _ = some (xs, tail) from by simpa [frame] using ih]
    rfl

theorem readFrameList_length {k : Nat} {bits tail : List Bool} {xs : List (List Bool)}
    (h : readFrameList k bits = some (xs, tail)) : xs.length = k := by
  induction k generalizing bits xs with
  | zero => cases h; rfl
  | succ k ih =>
    unfold readFrameList at h
    cases hf : readFrame bits with
    | none => simp [hf] at h
    | some p =>
      cases ht : readFrameList k p.2 with
      | none => simp [hf, ht] at h
      | some q =>
        simp only [hf, ht, bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [ih ht]

theorem stripLeadingFalse_cons_false (xs : List Bool) :
    stripLeadingFalse (false :: xs) = stripLeadingFalse xs := rfl

private theorem strip_seen_true (xs : List Bool) :
    stripLeadingFalseTable.scan true xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (List.cons b) ih

theorem stripLeadingFalse_cons_true (xs : List Bool) :
    stripLeadingFalse (true :: xs) = true :: xs :=
  congrArg (List.cons true) (strip_seen_true xs)

theorem stripLeadingFalse_bigEndian {w k : Nat} (hk : k < 2 ^ w) :
    stripLeadingFalse (bigEndian w k) = encodeNat k := by
  induction w with
  | zero =>
    have : k = 0 := by omega
    subst k; rfl
  | succ w ih =>
    unfold bigEndian
    rw [List.ofFn_succ]
    simp only [binaryTranscript, Fin.cases_zero, Fin.cases_succ, Nat.mod_eq_of_lt hk]
    by_cases h : 2 ^ w ≤ k
    · rw [decide_eq_true h, stripLeadingFalse_cons_true]
      have hsz : k.size = w + 1 := by
        apply Nat.le_antisymm (Nat.size_le.mpr hk)
        by_contra hlt
        have h1 := Nat.lt_size_self k
        have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k.size ≤ w by omega)
        omega
      unfold encodeNat; rw [hsz, List.ofFn_succ]
      simp [binaryTranscript, h, Nat.mod_eq_of_lt hk]
    · rw [decide_eq_false h, stripLeadingFalse_cons_false]
      exact ih (by omega)

theorem stripLeadingFalse_readNat (bits : List Bool) :
    stripLeadingFalse bits = encodeNat (readNat bits) := by
  have h1 : bits = bigEndian bits.length (readNat bits) := by
    unfold bigEndian readNat
    rw [encode_binaryValue bits.get]
    exact (List.ofFn_get bits).symm
  conv_lhs => rw [h1]
  exact stripLeadingFalse_bigEndian (binary_bound bits.get)

theorem readNat_append (a b : List Bool) :
    readNat (a ++ b) = readNat a * 2 ^ b.length + readNat b := by
  induction a with
  | nil => simp [readNat, binaryValue]
  | cons x xs ih =>
    unfold readNat at ih ⊢
    change (if x then 2 ^ (xs ++ b).length else 0) + binaryValue (xs ++ b).get =
      ((if x then 2 ^ xs.length else 0) + binaryValue xs.get) * 2 ^ b.length + binaryValue b.get
    rw [ih, List.length_append, pow_add]
    cases x <;> simp
    ring

theorem readNat_shiftRightBits (bits : List Bool) (k : Nat) :
    readNat (shiftRightBits bits k) = readNat bits / 2 ^ k := by
  unfold shiftRightBits
  by_cases h : k ≤ bits.length
  · have hsplit := (List.take_append_drop (bits.length - k) bits).symm
    have hlen : (bits.drop (bits.length - k)).length = k := by simp; omega
    have hlt : readNat (bits.drop (bits.length - k)) < 2 ^ k := by
      exact (binary_bound (bits.drop (bits.length - k)).get).trans_eq (congrArg (2 ^ ·) hlen)
    conv_rhs => rw [hsplit, readNat_append, hlen]
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [show bits.length - k = 0 by omega, List.take_zero]
    have hlt : readNat bits < 2 ^ k :=
      (binary_bound bits.get).trans (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt]; rfl

theorem testBitBigEndian_eq (bits : List Bool) (j : Nat) :
    testBitBigEndian bits j = ((readNat bits / 2 ^ j) % 2 == 1) := by
  have h0 : ∀ (xs : List Bool), xs ≠ [] →
      (readNat xs % 2 == 1) = xs[xs.length - 1]?.getD false := by
    intro xs hne
    induction xs with
    | nil => exact (hne rfl).elim
    | cons x xs ih =>
      cases xs with
      | nil => cases x <;> rfl
      | cons y ys =>
        have ht := ih (by simp)
        unfold readNat at ht ⊢
        have h2 : binaryValue (x :: y :: ys).get =
            (if x then 2 ^ (ys.length + 1) else 0) + binaryValue (y :: ys).get := rfl
        rw [h2, pow_succ]
        cases x <;> simpa [Nat.add_mod, Nat.mul_mod] using ht
  unfold testBitBigEndian
  by_cases hj : j < bits.length
  · rw [ite_eq_left hj, ← readNat_shiftRightBits]
    have hne : shiftRightBits bits j ≠ [] := by
      intro he; have := congrArg List.length he
      simp [shiftRightBits] at this; omega
    rw [h0 _ hne]
    simp only [shiftRightBits, List.length_take, Nat.min_eq_left (Nat.sub_le _ _),
      Nat.sub_sub, Nat.add_comm j 1]
    rw [List.getElem?_take_of_lt (by omega)]
  · rw [ite_eq_right hj]
    have hlt : readNat bits < 2 ^ j :=
      (binary_bound bits.get).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt]; rfl

end NPOracle.ReverseGame
