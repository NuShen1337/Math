import Theoretical.Machines.BitOracle.BitWriterModel
import Theoretical.Machines.BitOracle.BitSkip
import Theoretical.Machines.Core.TraceGenerator

namespace NPOracle.BitEmit

open ThresholdEncoding

variable {A B : Type} {s f g : A → List Bool} {m n : A → Nat} {p : A → Bool}

theorem Writes.from_function {h : FunctionOnBits} (hh : Computes h) (s : A → List Bool) :
    Writes s (fun a => h (s a)) := by
  obtain ⟨H, rfl⟩ := hh
  exact ⟨H, fun _ => rfl⟩

theorem Writes.computes {h : FunctionOnBits} (hh : Writes id h) : Computes h := by
  obtain ⟨H, e⟩ := hh
  exact ⟨H, funext e⟩

theorem Writes.reindex (hf : Writes s f) (u : B → A) : Writes (fun b => s (u b)) (fun b => f (u b)) := by
  obtain ⟨G, hg⟩ := hf
  exact ⟨G, fun b => hg (u b)⟩

theorem Writes.eq (hf : Writes s f) (h : ∀ a, f a = g a) : Writes s g := funext h ▸ hf

theorem Writes.after (hf : Writes s f) (hg : Writes f g) : Writes s g := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨BitGeneratorSerial.compose F G, fun a => ?_⟩
  exact (congrArg G.generate (hF a)).trans (hG a)

theorem Writes.map (hf : Writes s f) {g : FunctionOnBits} (hg : Computes g) :
    Writes s (fun a => g (f a)) := hf.after (Writes.from_function hg f)

theorem Writes.input (s : A → List Bool) : Writes s s := Writes.from_function self s

theorem Writes.fixed (s : A → List Bool) (bits : List Bool) : Writes s (fun _ => bits) :=
  Writes.from_function (constant bits) s

theorem Writes.append (hf : Writes s f) (hg : Writes s g) : Writes s (fun a => f a ++ g a) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  have h := BitEmit.append (show Computes F.generate from ⟨F,rfl⟩) (show Computes G.generate from ⟨G,rfl⟩)
  exact (Writes.from_function h s).eq fun a => by rw [hF,hG]

theorem Writes.branch (ht : Tests s p) (hf : Writes s f) (hg : Writes s g) :
    Writes s (fun a => if p a then f a else g a) := by
  obtain ⟨H, hH⟩ := ht
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  have h (b : Bool) (J : SATQueryCertificate.Generator) :=
    compose (BitEmit.append (show Computes H.generate from ⟨H,rfl⟩)
      (show Computes J.generate from ⟨J,rfl⟩)) (stream (keepWhen b) false)
  refine (Writes.from_function (BitEmit.append (h true F) (h false G)) s).eq fun a => ?_
  rw [hH,hF,hG]
  cases e : p a <;> simp [keep_value,e]

theorem Writes.liftIndex (hf : Writes s f) : Writes (indexedWord s) (fun v => f v.1) := by
  have h : Writes (indexedWord s) (fun v => s v.1) :=
    (Writes.from_function (stream BitStream.untag false) (indexedWord s)).eq (fun v => drop_index _ _)
  exact h.after (hf.reindex Prod.fst)

theorem Counts.index (s : A → List Bool) : Counts (indexedWord s) Prod.snd :=
  (Writes.from_function (stream indexOnes false) (indexedWord s)).eq (fun _ => first_ones _ _)

theorem Counts.constant (s : A → List Bool) (k : Nat) : Counts s (fun _ => k) :=
  Writes.fixed _ _

theorem Counts.unary (hm : Counts s m) : Writes s (fun a => ThresholdEncoding.unary (m a)) :=
  hm.append (Writes.fixed _ [false])

theorem Counts.add (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => m a + n a) :=
  (hm.append hn).eq (fun _ => (List.replicate_add ..).symm)

theorem Writes.drop (hf : Writes s f) (hm : Counts s m) : Writes s (fun a => (f a).drop (m a)) :=
  ((hm.unary.append hf).map BitSkip.computes).eq (fun _ => BitSkip.skip_unary _ _)

theorem Counts.sub (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => m a - n a) :=
  (hm.drop hn).eq (fun _ => by simp)

private theorem length_scan (w : List Bool) :
    allOnes.scan () w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (List.cons true) ih

theorem Writes.length (hf : Writes s f) : Counts s (fun a => (f a).length) :=
  (hf.map (stream allOnes false)).eq (fun _ => length_scan _)

private theorem first_scan (w : List Bool) :
    firstBit.apply false w = [w.headD false] := by
  have aux (b : Bool) (v : List Bool) : firstBit.scan (some b) v = [b] := by
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases w with
  | nil => rfl
  | cons b w => exact aux b w

theorem Writes.head (hf : Writes s f) : Tests s (fun a => (f a).headD false) :=
  (hf.map (stream firstBit false)).eq (fun _ => first_scan _)

theorem Writes.bit (hf : Writes s f) (hm : Counts s m) : Tests s (fun a => (f a)[m a]?.getD false) :=
  (hf.drop hm).head.eq fun a => by
    have e (w : List Bool) : w.headD false = w.head?.getD false := by cases w <;> rfl
    simp only [e, List.head?_drop]

theorem Counts.lt (hm : Counts s m) (hn : Counts s n) :
    Tests s (fun a => decide (m a < n a)) :=
  (hn.bit hm).eq fun a => by
    by_cases h : m a < n a <;> simp [h]

theorem Tests.not (hp : Tests s p) : Tests s (fun a => !p a) :=
  (Writes.branch hp (Writes.fixed _ [false]) (Writes.fixed _ [true])).eq
    fun a => by cases e : p a <;> simp [e]

theorem Counts.le (hm : Counts s m) (hn : Counts s n) :
    Tests s (fun a => decide (m a ≤ n a)) := by
  refine (hn.lt hm).not.eq fun a => ?_
  by_cases h : m a ≤ n a
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

theorem Counts.eval (hm : Counts s m) (q : Polynomial Nat) : Counts s (fun a => q.eval (m a)) := by
  have h := (hm.map (unary_polynomial q)).map (stream indexOnes false)
  refine h.eq fun a => ?_
  simpa using first_ones (q.eval (m a)) []

end NPOracle.BitEmit
