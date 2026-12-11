import Theoretical.Hierarchy.Advice.UniformLowerStore

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

variable {A : Type} {s tail : A → List Bool} {n k : A → Nat}
  {b : ∀ a, Builder (n a)} {read : ∀ a, Fin (k a) → Fin (n a + (b a).count)}
  {e : ∀ a, Emission (b a)}

theorem unpack (h : Writes s (fun a => packed (tail a) (e a))) :
    Writes s tail ∧ Counts s (fun a => (e a).result.val) ∧ Writes s (fun a => store (e a).built) := by
  obtain ⟨ht,hr⟩ := read_frame (w := tail) (r := fun a => result (e a)) h
  exact ⟨ht, Writes.splitUnary (n := fun a => (e a).result.val) (w := fun a => store (e a).built) hr⟩

theorem pack (ht : Writes s tail) (hi : Counts s (fun a => (e a).result.val))
    (hs : Writes s (fun a => store (e a).built)) :
    Writes s (fun a => packed (tail a) (e a)) := ht.pair (hi.unary.append hs)

theorem unpack_store (hs : Writes s (fun a => store (b a))) :
    Counts s (fun a => (b a).count) ∧ Writes s (fun a => table (rows (b a))) :=
  Writes.splitUnary hs

theorem record_writer {op l r o : A → Nat} (tag : Counts s op) (left : Counts s l)
    (right : Counts s r) (out : Counts s o) :
    Writes s (fun a => record (op a) (l a) (r a) (o a)) :=
  tag.unary.append (left.unary.append (right.unary.append out))

theorem append_store (hn : Counts s n) (hs : Writes s (fun a => store (b a)))
    (g : ∀ a, Gate (n a + (b a).count))
    (ht : Counts s (fun a => tag (g a))) (hl : Counts s (fun a => first (g a)))
    (hr : Counts s (fun a => second (g a))) :
    Writes s (fun a => store ((b a).appendGate (g a))) := by
  obtain ⟨hc,htab⟩ := unpack_store hs
  have row := record_writer ht hl hr (hn.add hc)
  refine ((hc.add (Counts.constant s 1)).unary.append (htab.append (row.pair (Writes.fixed s [])))).eq
    fun a => ?_
  rw [store,append_rows]
  simp [Builder.appendGate,table,encodeGate]

theorem emit_literal (hn : Counts s n) (hs : Writes s (fun a => store (b a)))
    (ht : Writes s tail) (value : A → Bool) (hv : Tests s value) :
    Writes s (fun a => packed (tail a) (emitFormula (b a) (read a) (.literal (value a)))) := by
  have op : Counts s (fun a => tag (Gate.literal (n := n a + (b a).count) (value a))) :=
    Writes.branch hv (Counts.constant _ 1) (Counts.constant _ 0) |>.eq fun a => by cases e : value a <;> simp [tag,e]
  exact pack ht (hn.add (unpack_store hs).1) (append_store hn hs (fun a => .literal (value a))
    op (Counts.constant _ 0) (Counts.constant _ 0))

theorem emit_input (hs : Writes s (fun a => store (b a))) (hw : Writes s (fun a => env (read a)))
    (ht : Writes s tail) (i : ∀ a, Fin (k a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => packed (tail a) (emitFormula (b a) (read a) (.input (i a)))) := by
  have value := Writes.lookupFn (xs := fun a j => List.replicate (read a j).val true) hw i hi
  exact pack ht value hs

theorem emit_neg (hn : Counts s n) (h : Writes s (fun a => packed (tail a) (e a))) :
    Writes s (fun a => packed (tail a) ((e a).append (.neg (e a).result))) := by
  obtain ⟨ht,hi,hs⟩ := unpack h
  exact pack ht (hn.add (unpack_store hs).1) (append_store hn hs (fun a => .neg (e a).result)
    (Counts.constant _ 3) hi (Counts.constant _ 0))

def binary (any : Bool) {n : Nat} {b : Builder n} (x : Emission b) (y : Emission x.built) :
    Emission b := if any then x.binary y Gate.or else x.binary y Gate.and

theorem emit_binary (any : Bool) (hn : Counts s n)
    (hi : Counts s (fun a => (e a).result.val)) (f : ∀ a, Emission (e a).built)
    (hf : Writes s (fun a => packed (tail a) (f a))) :
    Writes s (fun a => packed (tail a) (binary any (e a) (f a))) := by
  obtain ⟨ht,hj,hs⟩ := unpack hf
  cases any
  · exact pack ht (hn.add (unpack_store hs).1) (append_store hn hs
      (fun a => .and ((f a).readWire (e a).result) (f a).result) (Counts.constant _ 4) hi hj)
  · exact pack ht (hn.add (unpack_store hs).1) (append_store hn hs
      (fun a => .or ((f a).readWire (e a).result) (f a).result) (Counts.constant _ 5) hi hj)

end NPOracle.LocalArithmetization.UniformLower
