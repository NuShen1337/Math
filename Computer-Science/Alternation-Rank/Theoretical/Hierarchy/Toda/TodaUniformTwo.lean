import Theoretical.Hierarchy.Toda.TodaVoteSharp
import Theoretical.Hierarchy.Toda.TodaSharpBitInput
import Theoretical.Hierarchy.Toda.TodaSecondLevel

namespace NPOracle.TodaExistential.Timed.UniformTwo

open Turing Polynomial BitOracleTime SATQueryCertificate RawSATBatch BitEmit

private def ask : Machine where
  base := {
    K := Bool
    Γ := fun _ => Bool
    Λ := Unit
    σ := Unit
    k₀ := false
    k₁ := true
    main := ()
    initialState := ()
    m := fun _ => .halt }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := false
  queryAlphabet := Equiv.refl Bool
  calls := fun _ => true
  resume := fun _ b => .push true (fun _ => b) .halt

theorem np_pnp {L : List Bool → Prop} (h : InNP L) : InPNP L := by
  refine ⟨L,h,ask,1,fun w => ?_⟩
  let c := initList ask.base (w.map ask.inputAlphabet.symm)
  let d := TM2.stepAux (ask.resume () (characteristic L w)) () c.stk
  have read : (c.stk ask.queryStack).map ask.queryAlphabet = w := by
    change ((initList ask.base (w.map ask.inputAlphabet.symm)).stk ask.base.k₀).map
      (Equiv.refl Bool) = w
    rw [BitMachineCompose.init_at]
    exact (List.map_id _).trans (List.map_id _)
  have step : ask.step (characteristic L) c = some d := by
    change some (TM2.stepAux (ask.resume () (characteristic L ((c.stk ask.queryStack).map
      ask.queryAlphabet))) () c.stk) = _
    rw [read]
  rw [eval_one]
  exact ⟨d,⟨⟨⟨1,step⟩,le_rfl⟩⟩,rfl,rfl⟩

private theorem positive {A : Type} [Fintype A] (P : A → Prop) :
    0 < eventCount A P ↔ ∃ a, P a := by
  classical
  simp [eventCount,Finset.card_pos,Finset.Nonempty]

theorem np_of_tests (p : Polynomial Nat) (test : (w : List Bool) → Transcript (p.eval w.length) → Bool)
    (ht : Tests (fun a : (Σ w : List Bool, Transcript (p.eval w.length)) => beforeInput a.1 a.2)
      (fun a => test a.1 a.2)) :
    InNP (fun w => ∃ x, test w x = true) := by
  obtain ⟨P,total,h⟩ := TodaVote.sharp_of_tests p _ (fun _ => rfl) test ht
  refine ⟨P,total,funext fun w => propext ?_⟩
  change (∃ x, P.Accepts w x) ↔ _
  rw [← positive,← positive]
  exact iff_of_eq (congrArg (fun f : List Bool → Nat => 0 < f w) h)

def word (u : List Bool) := (CountAccess.argument u).take (CountAccess.index u)

theorem unframe (w x : List Bool) : word (frame w x) = w := by
  rw [frame,List.append_assoc,word,CountAccess.argument_eq,CountAccess.index_eq,List.take_left]

variable (G : Generator) (q : Polynomial Nat)

/-- The oracle input u contains both the instance and the first block.
The verifier's witness clock sees only the total length of u. -/
def counter (u : List Bool) (y : Transcript (q.eval u.length)) :=
  !(G.generate (frame u ((List.ofFn y).take (q.eval (word u).length)))).headD false

def Bad (u : List Bool) := ∃ y, counter G q u y = true

theorem bad_np : InNP (Bad G q) := by
  apply np_of_tests q (counter G q)
  let A := Σ w : List Bool, Transcript (q.eval w.length)
  let src := fun a : A => beforeInput a.1 a.2
  obtain ⟨hu,hy⟩ := read_frame (w := fun a : A => a.1) (r := fun a => List.ofFn a.2)
    (Writes.input src)
  obtain ⟨i,u⟩ := CountAccess.read hu
  have n := (u.take i).length.eval q
  have g := ((hu.length.unary.append hu).append (hy.take n)).map
    (show Computes G.generate from ⟨G,rfl⟩)
  exact g.head.not

private theorem bits {n : Nat} (xs : List Bool) (h : xs.length = n) :
    ∃ y : Transcript n, List.ofFn y = xs := by
  subst n
  exact ⟨xs.get,List.ofFn_get _⟩

theorem clean_iff (w x : List Bool) :
    ¬Bad G q (frame w x) ↔ ∀ y : Transcript (q.eval w.length),
      (G.generate (frame (frame w x) (List.ofFn y))).headD false = true := by
  let u := frame w x
  have le : q.eval w.length ≤ q.eval u.length := by
    apply nat_polynomial_eval_monotone
    simp only [u,frame,List.length_append]
    omega
  change (¬ ∃ y, counter G q u y = true) ↔ _
  simp only [not_exists,counter,show word u = w from unframe w x]
  constructor
  · intro h y
    obtain ⟨z,hz⟩ := bits (n := q.eval u.length)
      (List.ofFn y ++ List.replicate (q.eval u.length - q.eval w.length) false)
      (by rw [List.length_append,List.length_ofFn,List.length_replicate]; omega)
    have hh := h z
    rw [hz,List.take_left' List.length_ofFn] at hh
    simpa [u] using hh
  · intro h y
    obtain ⟨z,hz⟩ := bits (n := q.eval w.length) ((List.ofFn y).take (q.eval w.length))
      (by simp [List.length_take,le])
    rw [← hz,h z]
    decide

/-- An ordinary polynomial-time two-block test gives an NP machine
with NP access. The universal block is checked by a single negative
query to the language of counterexamples. -/
theorem compile {L : List Bool → Prop} (p : Polynomial Nat)
    (h : ∀ w : List Bool, L w ↔ ∃ x : Transcript (p.eval w.length),
      ∀ y : Transcript (q.eval w.length),
        (G.generate (frame (beforeInput w x) (List.ofFn y))).headD false = true) :
    InSigmaTwo L := by
  refine ⟨_,pnp_neg (np_pnp (bad_np G q)),p,fun w => ?_⟩
  rw [h]
  exact exists_congr fun x => (clean_iff G q w (List.ofFn x)).symm

theorem from_tests {L : List Bool → Prop} (p : Polynomial Nat)
    (test : (w : List Bool) → Transcript (p.eval w.length) → Transcript (q.eval w.length) → Bool)
    (ht : Tests (fun a : (Σ w : List Bool, Transcript (p.eval w.length) ×
        Transcript (q.eval w.length)) => beforeInput (beforeInput a.1 a.2.1) a.2.2)
      (fun a => test a.1 a.2.1 a.2.2))
    (h : ∀ w, L w ↔ ∃ x, ∀ y, test w x y = true) :
    InSigmaTwo L := by
  obtain ⟨H,hH⟩ := ht
  apply compile H q p
  intro w
  rw [h]
  refine exists_congr fun x => forall_congr' fun y => ?_
  have e : H.generate (frame (beforeInput w x) (List.ofFn y)) = [test w x y] := hH ⟨w,x,y⟩
  rw [e]
  rfl

end NPOracle.TodaExistential.Timed.UniformTwo
