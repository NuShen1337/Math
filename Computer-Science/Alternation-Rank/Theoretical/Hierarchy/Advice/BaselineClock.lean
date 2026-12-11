import Theoretical.Hierarchy.Advice.BaselinePacked
import Theoretical.Machines.BitOracle.BitChecks

namespace NPOracle.Baseline

open BitEmit AdaptiveSATBlocks Polynomial

variable {n l : Polynomial Nat}
  (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)

theorem verify_clock (clock : Clocked R)
    {X : Type} {s : X → List Bool} {m cut : X → Nat} (w : X → List Bool) (b : X → Bool)
    (t : ∀ x, Transcript (m x * n.eval (w x).length))
    (e : ∀ x, Transcript (m x + m x * l.eval (w x).length))
    (hw : Writes s w) (hb : Tests s b) (hm : Counts s m) (hc : Counts s cut)
    (ht : Writes s (fun x => List.ofFn (t x))) (he : Writes s (fun x => List.ofFn (e x))) :
    Checks s (fun x => verify (R (w x) (b x)) (cut x) (t x) (e x)) := by
  let z := fun x => readPair (m := m x) (n := m x * l.eval (w x).length) (e x)
  obtain ⟨pick,proofs⟩ := Writes.blocks (bits := e)
    (n := fun x => m x * l.eval (w x).length) hm he
  have col := Counts.column s m
  have flag := Tests.digit (f := fun a : Rows m => (z a.1).1) (pick.row m) (fun a => a.2) col
  have sample := Writes.subrow (bits := fun a : Rows m => t a.1)
    ((hw.length.eval n).row m) (ht.row m) (fun a => a.2) col
  have cert := Writes.subrow (bits := fun a : Rows m => (z a.1).2)
    ((hw.length.eval l).row m) (proofs.row m) (fun a => a.2) col
  have valid := clock (fun a : Rows m => w a.1) (fun a => b a.1)
    (fun a => readTable (t a.1) a.2) (fun a => readTable (z a.1).2 a.2)
    (hw.row m) (Writes.row hb m) sample cert
  have rows := Checks.all hm (fun x i => (z x).1 i = true →
    R (w x) (b x) (readTable (t x) i) (readTable (z x).2 i)) (flag.isTrue.imp valid)
  exact rows.and ((hc.le (hm.bits (fun x => (z x).1) flag)).check fun _ => decide_eq_true_iff)

/-- Real thresholds appear only in the probability hypotheses. The machine
computes the integer cut and checks each marked sample independently. -/
theorem clocked_two_sided (clock : Clocked R) (truth : List Bool → Bool)
    (k : Polynomial Nat) (cut : List Bool → Nat) (a : List Bool → ℝ)
    (hc : Counts id cut) (pos : ∀ i, 0 < k.eval i)
    (threshold : ∀ w : List Bool, ∀ j : Nat, cut w ≤ j ↔
      a w * ((3*(k.eval w.length)^2 : Nat) : ℝ) ≤ (j : ℝ))
    (high : ∀ w : List Bool, a w + 1 / ((k.eval w.length : Nat) : ℝ) ≤ rate (R w (truth w)))
    (low : ∀ w : List Bool, rate (R w (!(truth w))) ≤ a w - 1 / ((k.eval w.length : Nat) : ℝ)) :
    PublicCoin truth := by
  let m := fun i => 3 * (k.eval i)^2
  let M : Polynomial Nat := C 3 * k^2
  refine ⟨fun i => m i * n.eval i,fun i => m i + m i * l.eval i,
    (fun w b => verify (m := m w.length) (R w b) (cut w)),
    ⟨M*n,by funext i; simp [M,m]⟩,⟨M+M*l,by funext i; simp [M,m]⟩,?_,?_⟩
  · intro X s w b t e hw hb ht he
    have hm : Counts s (fun x => m (w x).length) :=
      (hw.length.eval M).same fun _ => by simp [M,m]
    exact verify_clock R clock w b t e hw hb hm (hc.pull w hw) ht he
  · exact fun w => packed_two_sided (R w) (truth w) (a w) (k.eval w.length) (cut w)
      (pos _) (threshold w) (high w) (low w)

end NPOracle.Baseline
