import Theoretical.Machines.BitOracle.BitEmitModel
import Theoretical.Machines.BitOracle.BitStream
import Theoretical.Machines.Core.IndexedGenerator
import Theoretical.Machines.BitOracle.BitGeneratorCollect

namespace NPOracle.BitEmit

open BitStream SATQueryCertificate ThresholdEncoding

theorem stream (T : Table) (rev : Bool) : Computes (T.apply rev) :=
  ⟨T.generator rev, rfl⟩

theorem compose {f g : FunctionOnBits} (hf : Computes f) (hg : Computes g) : Computes (fun w => g (f w)) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨BitGeneratorSerial.compose F G, rfl⟩

theorem retain {f : FunctionOnBits} (hf : Computes f) : Computes (fun w => w ++ f w) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨BitGeneratorRetain.retain F, rfl⟩

theorem loop (p : Polynomial Nat) {f : FunctionOnBits} (hf : Computes f) : Computes (indexed p f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨IndexedGenerator.tabulate F p, rfl⟩

private theorem copy_scan (w : List Bool) : identity.scan () w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (List.cons b) ih

theorem reverse : Computes List.reverse := by
  have h : identity.apply true = List.reverse := funext fun w => congrArg List.reverse (copy_scan w)
  exact h ▸ stream identity true

theorem self : Computes id := by
  have h : identity.apply false = id := funext copy_scan
  exact h ▸ stream identity false

private theorem count_scan (w : List Bool) : countBits.scan () w = unary w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (List.cons true) ih

theorem make_header : Computes header := by
  have h : (fun w : List Bool => countBits.apply true w) = fun w => (unary w.length).reverse :=
    funext fun w => congrArg List.reverse (count_scan w)
  have count : Computes (fun w : List Bool => (unary w.length).reverse) := h ▸ stream countBits true
  have run := compose (compose reverse (retain count)) reverse
  simp only [List.length_reverse, List.reverse_append, List.reverse_reverse] at run
  exact run

private theorem drop_after (w : List Bool) : untag.scan true w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (List.cons b) ih

theorem drop_index (i : Nat) (w : List Bool) : untag.apply false (unary i ++ w) = w := by
  induction i with
  | zero => exact drop_after w
  | succ i ih => exact ih

private noncomputable def collect (gs : List Generator) :=
  BitGeneratorCollect.collectResults 0 (gs.map fun g => BitGeneratorSerial.compose (untag.generator false) g)

private theorem collect_eq (gs : List Generator) (w : List Bool) :
    (collect gs).generate (header w) = gs.flatMap fun g => g.generate w := by
  have h := BitGeneratorCollect.collect_results_values w [] (gs.map fun g =>
    BitGeneratorSerial.compose (untag.generator false) g)
  simp only [List.append_nil] at h
  refine h.trans ?_
  rw [List.flatMap_map]
  change (gs.flatMap fun g => g.generate (untag.apply false (unary w.length ++ w))) = _
  rw [drop_index]

/-- Run a fixed list of machines on the same input. Their outputs can
have different lengths, including zero. -/
theorem gather (gs : List Generator) : Computes (fun w => gs.flatMap fun g => g.generate w) := by
  obtain ⟨front, eq⟩ := make_header
  refine ⟨BitGeneratorSerial.compose front (collect gs), ?_⟩
  funext w
  change (collect gs).generate (front.generate w) = _
  rw [eq, collect_eq]

theorem append {f g : FunctionOnBits} (hf : Computes f) (hg : Computes g) :
    Computes (fun w => f w ++ g w) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using gather [F, G]

private theorem mark_scan (b : Bool) (w : List Bool) : (mark b).scan () w = [b] := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem literal (b : Bool) : Computes (fun _ => [b]) := by
  have h : (mark b).apply false = fun _ => [b] := funext (mark_scan b)
  exact h ▸ stream (mark b) false

theorem constant (xs : List Bool) : Computes (fun _ => xs) := by
  induction xs with
  | nil => exact gather []
  | cons b _ ih => exact append (literal b) ih

theorem unary_polynomial (p : Polynomial Nat) : Computes (fun w => unary (p.eval w.length)) := by
  have h := append (loop p (literal true)) (literal false)
  have ones (k : Nat) : ((List.range k).flatMap fun _ => [true]) = List.replicate k true := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.range_succ, ih, List.replicate_succ']
  simp only [indexed, ones] at h
  exact h

private theorem keep_tail (b k : Bool) (w : List Bool) :
    (keepWhen b).scan (some k) w = if k then w else [] := by
  induction w with
  | nil => cases k <;> rfl
  | cons x w ih =>
    cases k
    · exact ih
    · exact congrArg (List.cons x) ih

theorem keep_value (b x : Bool) (w : List Bool) :
    (keepWhen b).apply false (x :: w) = if x = b then w else [] := by
  change (keepWhen b).scan (some (x == b)) w = _
  simp [keep_tail]

/-- A computed test bit may control the output of arbitrary generators. -/
theorem branch {test : List Bool → Bool} {yes no : FunctionOnBits}
    (ht : Computes (fun w => [test w])) (hy : Computes yes) (hn : Computes no) :
    Computes (fun w => if test w then yes w else no w) := by
  have h := append (compose (append ht hy) (stream (keepWhen true) false))
    (compose (append ht hn) (stream (keepWhen false) false))
  have eq (x : Bool) (a b : List Bool) :
      (keepWhen true).apply false ([x] ++ a) ++ (keepWhen false).apply false ([x] ++ b) =
        if x then a else b := by cases x <;> simp [keep_value]
  simp only [eq] at h
  exact h

end NPOracle.BitEmit
