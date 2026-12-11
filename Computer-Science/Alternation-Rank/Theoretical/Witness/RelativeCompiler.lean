import Theoretical.Witness.RelativeDirect

namespace NPOracle.OracleDiagonal.Relative

open WitnessBatchPlan

variable (q : Nat) (bg : Oracle) (s : Nat) {r m : Nat}

private theorem stop (cost : Nat) (b : Bool) : Fits q bg r m cost (fun _ => b) :=
  ⟨.stop b,fun _ _ => ⟨rfl,Nat.zero_le _⟩⟩

private theorem tick {n : Nat} {f : Oracle → Bool} (h : Fits q bg r m n f) :
    Fits q bg r m (n+1) f := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P,fun a z => ⟨(hP a z).1,(hP a z).2.trans n.le_succ⟩⟩

private theorem direct {n : Nat} (w : Word) (f : Bool → Oracle → Bool)
    (h : ∀ b, Fits q bg r m n (f b)) :
    Fits q bg r m (n+1) (fun O => f (O w) O) := by
  choose P hP using h
  rcases resolve q bg w with ⟨b,hb⟩ | ⟨u,hu⟩
  · refine tick q bg ⟨P b,fun a z => ?_⟩
    simp only [hb]
    exact hP b a z
  · refine ⟨.direct u P,fun a z => ?_⟩
    simp only [hu]
    have H := hP ((WitnessQuestion.member u).answer a z) a z
    exact ⟨H.1,(Nat.add_le_add_left H.2 1).trans_eq (Nat.add_comm 1 n)⟩

private theorem send {n : Nat} (qs : List LayerQuery) (allowed : Allowed s qs)
    (f : Word → Oracle → Bool) (hm : qs.length ≤ m)
    (h : ∀ bits, Fits q bg r (m-qs.length) n (f bits)) :
    Fits q bg (r+1) m (s*s+n) (fun O => f (qs.map (LayerQuery.answer O)) O) := by
  let us := qs.map (LayerQuery.compile q bg)
  suffices Fits q bg (r+1) (us.length + (m-qs.length)) (s*s+n)
      (fun O => f (qs.map (LayerQuery.answer O)) O) by
    rwa [show us.length = qs.length from List.length_map _, Nat.add_sub_of_le hm] at this
  choose P hP using h
  refine ⟨.batch us P,fun a z => ?_⟩
  have ht := batch_trace q us (fun v => (P v).tree) (fun u => u.answer a z)
  have he : us.map (fun u => u.answer a z) = qs.map (LayerQuery.answer (patched q bg a z)) := by
    simp only [us,List.map_map,Function.comp_def,LayerQuery.compile_answer,patched]
  simp only [tree,ht.1,ht.2,he,List.map_append,List.sum_append]
  exact ⟨(hP _ a z).1,Nat.add_le_add (compiled_cost s q bg qs allowed) (hP _ a z).2⟩

/-- The same plan works for every hidden table on this layer.
Only the background and the fixed outer random tape are known
at compilation time. -/
theorem compile {C : Type} (step : C → Action C) (t : Nat) (c : C) (hm : r*s ≤ m) :
    Fits q bg r m (r*(s*s)+t) (fun O => run step s O t r c) := by
  induction t generalizing r m c with
  | zero => exact stop q bg _ false
  | succ t ih =>
    rw [← Nat.add_assoc]
    cases e : step c with
    | halt b => simp only [run,e]; exact stop q bg _ b
    | next d => simp only [run,e]; exact tick q bg (ih d hm)
    | direct w k =>
      by_cases hw : w.length ≤ s
      · simp only [run,e,ite_eq_left hw]
        exact direct q bg w (fun b O => run step s O t r (k b)) (fun b => ih (k b) hm)
      · simp only [run,e,ite_eq_right hw]; exact stop q bg _ false
    | send qs k =>
      cases r with
      | zero => simp only [run,e]; exact stop q bg _ false
      | succ r =>
        by_cases h : Allowed s qs
        · simp only [run,e,ite_eq_left h]
          rw [Nat.succ_mul] at hm
          have le := h.1
          rw [Nat.succ_mul,Nat.add_comm (r*(s*s)),Nat.add_assoc (s*s)]
          exact tick q bg (send q bg s qs h (fun v O => run step s O t r (k v)) (by omega)
            (fun v => ih (k v) (by omega)))
        · simp only [run,e,ite_eq_right h]; exact stop q bg _ false

end NPOracle.OracleDiagonal.Relative
