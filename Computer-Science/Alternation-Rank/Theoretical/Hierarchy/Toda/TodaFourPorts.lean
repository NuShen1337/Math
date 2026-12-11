import Theoretical.Hierarchy.Toda.TodaFourPortsModel
import Theoretical.Machines.BitOracle.BitMachineComposeBridge

namespace NPOracle.TodaExistential.Timed.Ports

open Turing StateTransition

variable (V : ThreeBlockTime.Verifier)

abbrev Runs (x y : Cfg V) (n : Nat) :=
  Nonempty (EvalsToInTime (machine V).step x (some y) n)

private theorem one {x y : Cfg V} (h : (machine V).step x = some y) : Runs V x y 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {x y z : Cfg V} {p q : Nat} (a : Runs V x y p) (b : Runs V y z q) :
    Runs V x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ a b⟩

private theorem pop_tape (s : Bank V) (b : Bool) (d : List Bool) :
    Function.update (tapes V (b :: d) s) none d = tapes V d s := by
  funext k
  cases k with
  | none => rw [Function.update_self]; rfl
  | some k => rw [Function.update_of_ne (Option.some_ne_none _ : some k ≠ none)]; rfl

private theorem push_tape (s : Bank V) (i : Fin 4) (b : Bool) (d a : List Bool) :
    Function.update (tapes V d (fill V s i a)) (some (V.port i))
      (cast (V.binary i).symm b :: fill V s i a (V.port i)) =
      tapes V d (fill V s i (b :: a)) := by
  funext k
  cases k with
  | none => rw [Function.update_of_ne (Ne.symm (Option.some_ne_none _))]; rfl
  | some k =>
    by_cases e : k = V.port i
    · subst k
      simp [fill,tapes]
    · simp [fill,tapes,e]

private theorem transfer (s : Bank V) (i : Fin 4) (b : Bool) (d a : List Bool) :
    (machine V).step (cfg V (some (.inl i)) (true :: b :: d) (fill V s i a)) =
      some (cfg V (some (.inl i)) d (fill V s i (b :: a))) := by
  change some (TM2.stepAux (instructions V (some (.inl i))) (none,V.tm.initialState)
    (tapes V (true :: b :: d) (fill V s i a))) = _
  rw [instructions,TM2.stepAux]
  change some (TM2.stepAux _ (some true,V.tm.initialState)
    (Function.update (tapes V (true :: b :: d) (fill V s i a)) none (b :: d))) = _
  rw [pop_tape,TM2.stepAux]
  simp only [Option.getD_some,Bool.cond_true]
  rw [TM2.stepAux]
  change some (TM2.stepAux _ (some b,V.tm.initialState)
    (Function.update (tapes V (b :: d) (fill V s i a)) none d)) = _
  rw [pop_tape,TM2.stepAux]
  change some (TM2.stepAux (jump V (some (.inl i))) (some b,V.tm.initialState)
    (Function.update (tapes V d (fill V s i a)) (some (V.port i))
      (cast (V.binary i).symm b :: fill V s i a (V.port i)))) = _
  rw [push_tape]
  rfl

private theorem advance (s : Bank V) (i : Fin 4) (d : List Bool) :
    (machine V).step (cfg V (some (.inl i)) (false :: d) s) = some (cfg V (next V i) d s) := by
  change some (TM2.stepAux (instructions V (some (.inl i))) (none,V.tm.initialState)
    (tapes V (false :: d) s)) = _
  rw [instructions,TM2.stepAux]
  change some (TM2.stepAux _ (some false,V.tm.initialState)
    (Function.update (tapes V (false :: d) s) none d)) = _
  rw [pop_tape]
  rfl

private theorem load_aux (s : Bank V) (i : Fin 4) (w d a : List Bool) :
    Runs V (cfg V (some (.inl i)) (w.flatMap (fun b => [true,b]) ++ false :: d) (fill V s i a))
      (cfg V (next V i) d (fill V s i (w.reverse ++ a))) (w.length + 1) := by
  induction w generalizing a with
  | nil => exact one V (advance V _ i d)
  | cons b w ih =>
    rw [List.length_cons, Nat.add_comm (w.length + 1) 1, List.reverse_cons, List.append_assoc]
    exact follow V (one V (transfer V s i b _ a)) (ih (b :: a))

theorem load_one (s : Bank V) (i : Fin 4) (w d : List Bool) (blank : s (V.port i) = []) :
    Runs V (cfg V (some (.inl i)) (packet w ++ d) s)
      (cfg V (next V i) d (fill V s i w)) (w.length + 1) := by
  have e : fill V s i [] = s := by
    unfold fill
    rw [List.map_nil,← blank,Function.update_eq_self]
  have r := load_aux V s i w.reverse d []
  rw [e,List.reverse_reverse,List.append_nil,List.length_reverse] at r
  rw [packet,List.append_assoc]
  exact r

private theorem start_eq (data : List Bool) :
    initList (machine V) data = cfg V (some (.inl 0)) data (fun _ => []) := by
  refine congrArg (TM2.Cfg.mk (some (some (.inl 0) : Label V)) (none,V.tm.initialState)) ?_
  funext k
  cases k with
  | none => exact BitMachineCompose.init_at (machine V) data
  | some k => exact BitMachineCompose.init_else (machine V) data (Option.some_ne_none k)

private theorem map_cast {α : Type} (e : α = Bool) (w : List Bool) :
    w.map (cast e.symm) = cast (congrArg List e.symm) w := by
  subst α
  exact List.map_id w

private theorem loaded (w a b c : List Bool) :
    fill V (fill V (fill V (fill V (fun _ => []) 0 w) 1 a) 2 b) 3 c = V.load w a b c := by
  funext k
  by_cases h : ∃ i, V.port i = k
  · obtain ⟨i,rfl⟩ := h
    rw [V.reads]
    fin_cases i <;> simp [fill, ThreeBlockTime.strings, V.distinct.eq_iff]
    · exact map_cast (V.binary 0) w
    · exact map_cast (V.binary 1) a
    · exact map_cast (V.binary 2) b
    · exact map_cast (V.binary 3) c
  · rw [V.blank _ _ _ _ _ h]
    have diff (i) : k ≠ V.port i := fun e => h ⟨i,e.symm⟩
    simp [fill,diff]

theorem load_all (w a b c : List Bool) :
    Runs V (initList (machine V) (pack w a b c))
      (cfg V (some (.inr V.tm.main)) [] (V.load w a b c))
      (w.length + a.length + b.length + c.length + 4) := by
  let s : Bank V := fun _ => []
  let t := fill V s 0 w
  let u := fill V t 1 a
  let v := fill V u 2 b
  have h₀ := load_one V s 0 w (packet a ++ (packet b ++ packet c)) rfl
  have h₁ := load_one V t 1 a (packet b ++ packet c) (by simp [t,s,fill,V.distinct.eq_iff])
  have h₂ := load_one V u 2 b (packet c) (by simp [u,t,s,fill,V.distinct.eq_iff])
  have h₃ := load_one V v 3 c [] (by simp [v,u,t,s,fill,V.distinct.eq_iff])
  rw [List.append_nil] at h₃
  rw [start_eq,← loaded,show w.length + a.length + b.length + c.length + 4 =
    w.length + 1 + (a.length + 1) + (b.length + 1) + (c.length + 1) by omega]
  exact follow V (follow V (follow V h₀ h₁) h₂) h₃

private theorem image (c : V.tm.Cfg) :
    StackPhaseLink.image (phase V) (fun _ => []) c =
      ⟨some (c.l.elim none (fun l => some (.inr l))),(none,c.var),tapes V [] c.stk⟩ := by
  refine congrArg (TM2.Cfg.mk (some (c.l.elim none (fun l => some (.inr l)) : Label V)) (none,c.var)) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ e => Option.some.inj e)
  · intro k; rfl
  · rintro (_ | k) h
    · rfl
    · exact False.elim (h ⟨k,rfl⟩)

theorem simulate {clock : Polynomial Nat} {w a b c : List Bool} {bit : Bool}
    (run : V.runs clock w a b c bit) :
    ∃ d : (machine V).Cfg, Runs V (initList (machine V) (pack w a b c)) d
      (w.length + a.length + b.length + c.length + 4 + clock.eval w.length + 1) ∧
      d.l = none ∧ d.stk (machine V).k₁ = [cast V.output.symm bit] := by
  obtain ⟨d,h,halt,out⟩ := run
  have main := StackPhaseLink.embed_run (phase V) (fun _ _ e => Option.some.inj e) (fun _ => rfl)
    (fun _ => []) V.tm.m (instructions V) (fun _ => rfl) h
  erw [image,image,halt] at main
  have finish : Runs V ⟨some none,(none,d.var),tapes V [] d.stk⟩
      ⟨none,(none,d.var),tapes V [] d.stk⟩ 1 := one V rfl
  refine ⟨_,follow V (follow V (load_all V w a b c) main) finish,rfl,?_⟩
  exact out.trans (map_cast V.output [bit]).symm

end NPOracle.TodaExistential.Timed.Ports
