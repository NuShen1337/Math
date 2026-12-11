import Theoretical.Hierarchy.Advice.RandomQueryModel
import Theoretical.Machines.Core.UnaryScheduleTM
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

abbrev RunsIn (a b : Cfg G p q) (t : Nat) :=
  Nonempty (EvalsToInTime (machine G p q).step a (some b) t)
theorem one {a b : Cfg G p q} (h : (machine G p q).step a = some b) : RunsIn G p q a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩
theorem follow {a b c : Cfg G p q} {m n : Nat} (h : RunsIn G p q a b m) (g : RunsIn G p q b c n) :
    RunsIn G p q a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine G p q).step m n a b (some c) h g⟩
theorem widen {a b : Cfg G p q} {m n : Nat} (h : RunsIn G p q a b m) (le : m ≤ n) :
    RunsIn G p q a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

abbrev Table := UnaryScheduleTM.Tapes 1
def banks (work : Work G) (src rev coins output : List Bool) (s t : Table) : Tapes G
  | .inl k => work k
  | .inr (.inl .input) => src
  | .inr (.inl .rev) => rev
  | .inr (.inl .coins) => coins
  | .inr (.inl .output) => output
  | .inr (.inr (false,k)) => s k
  | .inr (.inr (true,k)) => t k

def config (l : Label G p q) (t : Tapes G) : Cfg G p q := ⟨some l,.inr none,t⟩
def seed (n : Nat) : Table
  | .inl false => List.replicate n true
  | _ => []
def pool (n base count : Nat) : Table :=
  UnaryScheduleTM.bank (List.replicate n true) [] base false 0 (fun _ => count)

def startLeft (src rev : List Bool) (n : Nat) :=
  config G p q ((left G p q).label (.inl false)) (banks G (fun _ => []) src rev [] [] (seed n) (seed 0))
def body (src rev : List Bool) (n j : Nat) :=
  config G p q (.inl .body) (banks G (fun _ => []) src rev [] [] (pool n n j) (seed 0))
def startRight (src rev : List Bool) (n m : Nat) :=
  config G p q ((right G p q).label (.inl false)) (banks G (fun _ => []) src rev [] [] (pool n n 0) (seed m))
def taking (src rev coins : List Bool) (n m j : Nat) :=
  config G p q (.inl .take) (banks G (fun _ => []) src rev coins [] (pool n n 0) (pool m m j))

theorem first_schedule (src rev : List Bool) (n : Nat) :
    RunsIn G p q (startLeft G p q src rev n) (body G p q src rev n (n+p.eval n))
      ((UnaryScheduleTM.timeBound (first p)).eval n) := by
  let P := left G p q
  let raw := List.replicate n true
  let t := banks G (fun _ => []) src rev [] [] (seed n) (seed 0)
  have inj : Function.Injective P.slot := fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
  have run := StackPhaseLink.embed_run P inj (fun _ => rfl) t
    (UnaryScheduleTM.instructions (first p)) (instructions G p q) (fun _ => rfl)
    (UnaryScheduleTM.run_schedule (first p) raw)
  have start : StackPhaseLink.image P t (initList (UnaryScheduleTM.machine (first p)) raw) =
      startLeft G p q src rev n := by
    refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
    apply StackPhaseLink.place_agrees P inj
    · rintro (b|b)
      · cases b <;> rfl
      · rfl
    · exact fun _ _ => rfl
  have stop : StackPhaseLink.image P t (UnaryScheduleTM.final (first p) raw) =
      body G p q src rev n (n+p.eval n) := by
    have eq : (UnaryScheduleTM.final (first p) raw).stk = pool n n (n+p.eval n) := by
      simp only [UnaryScheduleTM.final, raw, List.length_replicate, pool,first,eval_add,eval_X]
    refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
    apply StackPhaseLink.place_agrees P inj
    · rw [eq]; exact fun _ => rfl
    · rintro (k|(a|⟨b,s⟩)) outside
      · rfl
      · cases a <;> rfl
      · cases b
        · exact False.elim (outside ⟨s,rfl⟩)
        · rfl
  rw [← start,← stop]
  rw [show raw.length = n from List.length_replicate] at run
  exact run

theorem second_schedule (src rev : List Bool) (n m : Nat) :
    RunsIn G p q (startRight G p q src rev n m) (taking G p q src rev [] n m (q.eval m))
      ((UnaryScheduleTM.timeBound (second q)).eval m) := by
  let P := right G p q
  let raw := List.replicate m true
  let t := banks G (fun _ => []) src rev [] [] (pool n n 0) (seed m)
  have inj : Function.Injective P.slot := fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
  have run := StackPhaseLink.embed_run P inj (fun _ => rfl) t
    (UnaryScheduleTM.instructions (second q)) (instructions G p q) (fun _ => rfl)
    (UnaryScheduleTM.run_schedule (second q) raw)
  have start : StackPhaseLink.image P t (initList (UnaryScheduleTM.machine (second q)) raw) =
      startRight G p q src rev n m := by
    refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
    apply StackPhaseLink.place_agrees P inj
    · rintro (b|b)
      · cases b <;> rfl
      · rfl
    · exact fun _ _ => rfl
  have stop : StackPhaseLink.image P t (UnaryScheduleTM.final (second q) raw) =
      taking G p q src rev [] n m (q.eval m) := by
    have eq : (UnaryScheduleTM.final (second q) raw).stk = pool m m (q.eval m) := by
      simp only [UnaryScheduleTM.final, raw, List.length_replicate, pool,second]
    refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
    apply StackPhaseLink.place_agrees P inj
    · rw [eq]; exact fun _ => rfl
    · rintro (k|(a|⟨b,s⟩)) outside
      · rfl
      · cases a <;> rfl
      · cases b
        · rfl
        · exact False.elim (outside ⟨s,rfl⟩)
  rw [← start,← stop]
  rw [show raw.length = m from List.length_replicate] at run
  exact run

end

end NPOracle.RandomQuery
