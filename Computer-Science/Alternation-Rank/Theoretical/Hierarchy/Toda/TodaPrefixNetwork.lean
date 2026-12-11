import Theoretical.Hierarchy.Toda.TodaPrefixNetworkModel
import Theoretical.Hierarchy.Toda.TodaScan

namespace NPOracle.TodaExistential

open ParityIsolation

namespace Network

variable {α β S : Type} {n w : Nat}

def Builds (x : α → Bool) (C : Builder α β w) (f : Transcript w → Bool) : Prop :=
  ∀ v, (C v).Computes x (f (x ∘ v))

theorem negate_builds (x : α → Bool) (C : Builder α β w) (f : Transcript w → Bool)
    (h : Builds x C f) : Builds x (negate C) (negateVerifier f) := by
  intro wire
  exact static_computes wire (fun _ => C) _ x (fun _ => f) (fun t => !t 0)
    (fun _ => h) (fun _ => direct_computes _ _)

theorem amplify_builds (x : α → Bool) (C : S → Wires α n → Builder α β w)
    (f : S → Transcript n → Transcript w → Bool)
    (h : ∀ s v, Builds x (C s v) (f s (x ∘ v))) (tapes : AmplifiedSeed S n) (v : Wires α n) :
    Builds x (amplify C tapes v) (amplified f tapes (x ∘ v)) := by
  intro wire
  exact static_computes wire (fun i => C (tapes i) v) votes x (fun i => f (tapes i) (x ∘ v))
    majority (fun i => h (tapes i) v) (fun y => votes_computes y x)

private theorem any_eval {q : Nat} (x : α → Bool) (t : Wires α q) :
    (UnboundedFormula.any fun i => .input (t i)).eval x = (List.ofFn (x ∘ t)).any id := by
  apply Bool.eq_iff_iff.mpr
  simp only [UnboundedFormula.eval_any, UnboundedFormula.eval_input, List.any_eq_true, List.mem_ofFn, id_eq]
  exact ⟨fun ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩

theorem isolate_builds (x : α → Bool) (C : Wires α n → Builder α β w)
    (f : Transcript n → Transcript w → Bool) (h : ∀ v, Builds x (C v) (f (x ∘ v)))
    (tape : BatchTape n) : Builds x (isolate C tape) (existentialVerifier f tape) := by
  intro wire
  unfold isolate existentialVerifier
  apply static_computes
  · intro i bits
    let p := (finProdFinEquiv (m := 9) (n := n + 3)).symm i
    let v := fun j : Fin n => bits (j.castAdd w)
    let y := fun j : Fin w => bits (j.natAdd n)
    have hc := conjunction_computes (hash_computes p.2 (tape p.1 p.2) v x) (h v y)
    change Computes _ x
      (tensorCheck f (tape p.1 p.2) (x ∘ v) (x ∘ y))
    unfold tensorCheck
    have eq (P : Prop) [Decidable P] (b : Bool) : (if P then b else false) = (decide P && b) := by
      by_cases hp : P <;> simp [hp]
    rw [eq]
    exact hc
  · intro t
    rw [← any_eval]
    exact direct_computes _ _

theorem existential_builds (x : α → Bool) (C : S → Wires α n → Builder α β w)
    (f : S → Transcript n → Transcript w → Bool)
    (h : ∀ s v, Builds x (C s v) (f s (x ∘ v))) (tape : AmplifiedSeed S n × DoubleTape n) :
    Builds x (existential C tape) (existentialStep f tape) := by
  intro wire
  unfold existential existentialStep twoIsolationVerifier
  apply static_computes
  · intro i
    exact isolate_builds x _ _ (amplify_builds x C f h tape.1) _
  · intro t
    have eq : (UnboundedFormula.either (.input (t 0)) (.input (t 1))).eval x =
        ((x ∘ t) 0 || (x ∘ t) 1) := UnboundedFormula.eval_either _ _ _
    rw [← eq]
    exact direct_computes _ _

theorem universal_builds (x : α → Bool) (C : S → Wires α n → Builder α β w)
    (f : S → Transcript n → Transcript w → Bool)
    (h : ∀ s v, Builds x (C s v) (f s (x ∘ v))) (tape : AmplifiedSeed S n × DoubleTape n) :
    Builds x (universal C tape) (universalStep f tape) := by
  apply negate_builds
  apply existential_builds
  exact fun s v => negate_builds x _ _ (h s v)

end Network

namespace Quantifiers

open Network

private theorem network_computes {α : Type} (x : α → Bool) (qs : Quantifiers)
    (p : (Inputs qs → α) → UnboundedFormula α) (m : (Inputs qs → Bool) → Bool)
    (h : ∀ v, (p v).eval x = m (x ∘ v)) (s : Seed qs) :
    Builds x (network qs p s) (compile qs (fun a => m (valuation qs a)) s) := by
  induction qs with
  | done =>
    intro wire
    have he : x ∘ (Empty.elim : Empty → α) = Empty.elim := Subsingleton.elim _ _
    have h₀ : (p Empty.elim).eval x = m Empty.elim := (h Empty.elim).trans (congrArg m he)
    exact Eq.mp (congrArg ((direct (p Empty.elim)).Computes x) h₀) (direct_computes _ _)
  | existsBits n rest ih | forallBits n rest ih =>
    first | apply existential_builds | apply universal_builds
    intro t v
    apply ih (fun y => p (Sum.elim v y)) (fun z => m (Sum.elim (x ∘ v) z)) _ t
    intro y
    refine (h (Sum.elim v y)).trans (congrArg m ?_)
    funext i
    change Fin n ⊕ Inputs rest at i
    cases i <;> rfl

theorem matrix_network_correct (qs : Quantifiers) (p : UnboundedFormula (Inputs qs)) (s : Seed qs)
    (x : Transcript (witnessWidth qs)) :
    (matrixNetwork qs p s).Computes x (compile qs (matrix qs p) s x) :=
  network_computes x qs p.renameInputs (fun z => p.eval z)
    (fun v => UnboundedFormula.rename_inputs_eval v p x) s id

end Quantifiers
end NPOracle.TodaExistential
