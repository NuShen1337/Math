import Theoretical.Machines.Core.UnaryHornerTMModel
import Theoretical.Machines.Core.UnaryProductTM

namespace NPOracle.UnaryHornerTM

open Turing StateTransition
open UnaryProductTM (cells)

private abbrev RunsIn (coefficients : List Nat) (x y : Cfg coefficients.length) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine coefficients).step x (some y) n)

private theorem one {coefficients : List Nat} {x y : Cfg coefficients.length}
    (h : (machine coefficients).step x = some y) : RunsIn coefficients x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {coefficients : List Nat} {x y z : Cfg coefficients.length} {p q : Nat}
    (a : RunsIn coefficients x y p) (b : RunsIn coefficients y z q) : RunsIn coefficients x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine coefficients).step p q _ _ _ a b⟩

private theorem slots {n : Nat} (i : Fin n) (active : Bool) : Function.Injective (phase i active).slot := by
  cases active <;> intro a b h <;> cases a <;> cases b <;> simp [phase] at h ⊢

private theorem image_config (coefficients : List Nat) (i : Fin coefficients.length) (active : Bool)
    (label : Option UnaryProductTM.Label) (base value result : Nat) :
    StackPhaseLink.image (phase i active) (fun _ => []) (UnaryProductTM.config label value base 0 (cells result)) =
      config (some (label.elim (.commit i active) (.product i active))) active base value result := by
  apply congrArg (TM2.Cfg.mk _ false)
  apply StackPhaseLink.place_agrees _ (slots i active)
  · intro k
    cases active <;> cases k <;> rfl
  · intro k outside
    exfalso
    apply outside
    cases active <;> rcases k with (k | k) <;> cases k
    all_goals first | exact ⟨.base, rfl⟩ | exact ⟨.scratch, rfl⟩ | exact ⟨.count, rfl⟩ | exact ⟨.output, rfl⟩

private theorem product (coefficients : List Nat) (i : Fin coefficients.length) (active : Bool) (base value : Nat) :
    RunsIn coefficients (config (some (.product i active .next)) active base value 0)
      (config (some (.commit i active)) active base 0 (value * base)) (value * (2 * base + 3) + 1) := by
  have run := StackPhaseLink.embed_run (phase i active) (slots i active) (fun _ => rfl) (fun _ => [])
    UnaryProductTM.instructions (instructions coefficients) (fun _ => rfl) (UnaryProductTM.run_product value base [])
  change Nonempty (EvalsToInTime _
    (StackPhaseLink.image (phase i active) (fun _ => []) (UnaryProductTM.config (some .next) value base 0 (cells 0)))
    (some (StackPhaseLink.image (phase i active) (fun _ => []) (UnaryProductTM.config none 0 base 0 (cells (value * base) ++ [])))) _) at run
  simp only [List.append_nil, image_config] at run
  exact run

private theorem push_cells {n : Nat} (slot : Slot) (count : Nat) (tail : Code n) (state : Bool) (contents : Slot → List Bool) :
    TM2.stepAux (pushCells slot count tail) state contents = TM2.stepAux tail state
      (Function.update contents slot (cells count ++ contents slot)) := by
  induction count generalizing contents with
  | zero => rw [pushCells, show cells 0 ++ contents slot = contents slot from rfl, Function.update_eq_self]
  | succ count ih =>
    rw [pushCells, TM2.stepAux, ih, Function.update_self, Function.update_idem]
    have eq : cells count ++ true :: contents slot = cells (count + 1) ++ contents slot := by
      simp only [cells, List.replicate_add, List.append_assoc]; rfl
    rw [eq]

private theorem commit (coefficients : List Nat) (i : Fin coefficients.length) (active : Bool) (base result : Nat) :
    (machine coefficients).step (config (some (.commit i active)) active base 0 result) =
      some (config (some (.enter i.succ (!active))) (!active) base (result + coefficients[i]) 0) := by
  change some (TM2.stepAux (pushCells (.inr (!active)) coefficients[i] (.goto fun _ => .enter i.succ (!active))) false _) = _
  rw [push_cells]
  apply congrArg some
  refine congrArg (TM2.Cfg.mk (some (Label.enter i.succ (!active))) false) ?_
  funext slot
  cases active <;> rcases slot with (slot | slot) <;> cases slot <;>
    simp [cells, List.replicate_append_replicate, Nat.add_comm]

private theorem cycle (coefficients : List Nat) (i : Fin coefficients.length) (active : Bool) (base value : Nat) :
    RunsIn coefficients (config (some (.enter i.castSucc active)) active base value 0)
      (config (some (.enter i.succ (!active))) (!active) base (value * base + coefficients[i]) 0)
      (value * (2 * base + 3) + 3) := by
  have step : (machine coefficients).step (config (some (.enter i.castSucc active)) active base value 0) =
      some (config (some (.product i active .next)) active base value 0) := by
    change some (TM2.stepAux (instructions coefficients (.enter i.castSucc active)) false _) = _
    simp only [instructions, Fin.val_castSucc, dite_eq_left i.isLt]
    rfl
  have chain := follow (follow (one step) (product coefficients i active base value))
    (one (commit coefficients i active base (value * base)))
  rw [show 1 + (value * (2 * base + 3) + 1) + 1 = value * (2 * base + 3) + 3 by omega] at chain
  exact chain

private theorem last (coefficients : List Nat) (active : Bool) (base value : Nat) :
    (machine coefficients).step (config (some (.enter (Fin.last coefficients.length) active)) active base value 0) =
      some (config none active base value 0) := by
  change some (TM2.stepAux (instructions coefficients (.enter (Fin.last coefficients.length) active)) false _) = _
  simp only [instructions, Fin.val_last, lt_irrefl, dite_false]
  rfl

private theorem run_suffix (coefficients : List Nat) (base : Nat) (rest : List Nat)
    (start : Fin (coefficients.length + 1)) (suffix : coefficients.drop start.val = rest) (active : Bool) (value : Nat) :
    RunsIn coefficients (config (some (.enter start active)) active base value 0)
      (config none (finalSlot rest.length active) base (evaluate rest base value) 0) (clock base rest value) := by
  induction rest generalizing start active value with
  | nil =>
    have eq : start = Fin.last coefficients.length := by
      apply Fin.ext
      have h := congrArg List.length suffix
      simp only [List.length_drop, List.length_nil] at h
      simp only [Fin.val_last]
      have := start.isLt
      omega
    subst start
    exact one (last coefficients active base value)
  | cons c rest ih =>
    have hd : start.val < coefficients.length := by
      have h := congrArg List.length suffix
      simp only [List.length_drop, List.length_cons] at h
      omega
    let i : Fin coefficients.length := ⟨start.val, hd⟩
    have eq : start = i.castSucc := rfl
    have head : coefficients[i] = c := by
      change coefficients[start.val] = c
      have h := congrArg List.head? suffix
      simpa only [List.head?_drop, List.head?_cons, List.getElem?_eq_getElem hd, Option.some.injEq] using h
    have tail : coefficients.drop i.succ.val = rest := by
      rw [Fin.val_succ, ← List.drop_drop, suffix]
      rfl
    have next := ih i.succ tail (!active) (value * base + c)
    have run := cycle coefficients i active base value
    rw [← eq, head] at run
    exact follow run next

/-- Evaluate a fixed Horner list on a unary input. The selected final
accumulator holds the exact natural number, and the base remains intact. -/
theorem run_horner (coefficients : List Nat) (base : Nat) :
    RunsIn coefficients (config (some (.enter 0 false)) false base 0 0)
      (config none (finalSlot coefficients.length false) base (evaluate coefficients base 0) 0)
      (clock base coefficients 0) :=
  run_suffix coefficients base coefficients 0 List.drop_zero false 0

open Polynomial in
theorem clock_eval (coefficients : List Nat) (base : Nat) (v : Polynomial Nat) :
    (clockPolynomial coefficients v).eval base = clock base coefficients (v.eval base) := by
  induction coefficients generalizing v with
  | nil => simp [clock, clockPolynomial]
  | cons c cs ih =>
    simp only [clock, clockPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ih]

open Polynomial in
private theorem evaluate_bounded (length : Nat) (p : Polynomial Nat) (base : Nat)
    (bound : p = 0 ∨ p.natDegree < length) : evaluate (coefficientsUpTo length p) base 0 = p.eval base := by
  induction length generalizing p with
  | zero =>
    rcases bound with (rfl | impossible)
    · simp [coefficientsUpTo, evaluate]
    · omega
  | succ n ih =>
    have smaller : p.divX = 0 ∨ p.divX.natDegree < n := by
      by_cases h : p.natDegree = 0
      · exact Or.inl (divX_eq_zero_iff.mpr (eq_C_of_natDegree_eq_zero h))
      · right
        rw [natDegree_divX_eq_natDegree_tsub_one]
        rcases bound with (rfl | bound)
        · simp at h
        · omega
    have step := congrArg (Polynomial.eval base) (divX_mul_X_add p)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at step
    simp only [coefficientsUpTo, evaluate, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (congrArg (fun value => value * base + p.coeff 0) (ih p.divX smaller)).trans step

theorem evaluate_coefficients (p : Polynomial Nat) (base : Nat) : evaluate (coefficientsOf p) base 0 = p.eval base :=
  evaluate_bounded _ p base (Or.inr (Nat.lt_succ_self _))

/-- Every fixed natural polynomial has an exact finite unary evaluator
with a polynomial clock in the input length. -/
theorem run_polynomial (p : Polynomial Nat) (base : Nat) :
    let cs := coefficientsOf p
    RunsIn cs (config (some (.enter 0 false)) false base 0 0)
      (config none (finalSlot cs.length false) base (p.eval base) 0)
      ((clockPolynomial cs 0).eval base) := by
  dsimp only
  rw [clock_eval, Polynomial.eval_zero, ← evaluate_coefficients]
  exact run_horner (coefficientsOf p) base

end NPOracle.UnaryHornerTM
