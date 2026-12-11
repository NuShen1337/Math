import Theoretical.Transfer.Quantum.QuantumOracleBackendRouting
import Theoretical.Transfer.Quantum.QuantumOracleBackendResources

set_option backward.isDefEq.respectTransparency false

/-!
# One oracle site as a flat, guarded finite quantum program

The source wire bank, the primitive's copied classical input/private bank,
one guard scratch bit and the measured output bank are disjoint. All routing
and masking consists of actual NAND instructions. The quantum register is
the primitive's actual private register and starts at zero for this site.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

namespace FlatSite
variable {w a b : Nat}

def privateWidth (p : Primitive a b) : Nat := a + p.classicalPrivate + (1 + b)
def width (w : Nat) (p : Primitive a b) : Nat := w + privateWidth p

def sourceWire (w : Nat) (p : Primitive a b) : Fin w ↪ Fin (width w p) where
  toFun i := i.castAdd (privateWidth p)
  inj' := by intro i j h; exact Fin.ext (congrArg (fun k : Fin (width w p) => k.val) h)

def localWire (w : Nat) (p : Primitive a b) : Fin (a + p.classicalPrivate) ↪ Fin (width w p) where
  toFun i := (i.castAdd (1 + b)).natAdd w
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change w + i.val = w + j.val at hv
    omega

def inputWire (w : Nat) (p : Primitive a b) : Fin a ↪ Fin (width w p) where
  toFun i := localWire w p (i.castAdd p.classicalPrivate)
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin (a + p.classicalPrivate) => k.val)
      ((localWire w p).injective h)

def scratchWire (w : Nat) (p : Primitive a b) : Fin (width w p) :=
  (((0 : Fin (1 + b)).natAdd (a + p.classicalPrivate))).natAdd w

def resultWire (w : Nat) (p : Primitive a b) : Fin b ↪ Fin (width w p) where
  toFun i := ((i.natAdd 1).natAdd (a + p.classicalPrivate)).natAdd w
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change w + (a + p.classicalPrivate + (1 + i.val)) =
      w + (a + p.classicalPrivate + (1 + j.val)) at hv
    omega

theorem source_local_disjoint (p : Primitive a b) (i : Fin w)
    (j : Fin (a + p.classicalPrivate)) : sourceWire w p i ≠ localWire w p j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = w + j.val at hv
  omega

theorem scratch_local_disjoint (p : Primitive a b) (j : Fin (a + p.classicalPrivate)) :
    scratchWire w p ≠ localWire w p j := by
  intro h
  have hv := congrArg Fin.val h
  change w + (a + p.classicalPrivate + 0) = w + j.val at hv
  omega

theorem source_scratch_disjoint (p : Primitive a b) (i : Fin w) :
    sourceWire w p i ≠ scratchWire w p := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = w + (a + p.classicalPrivate + 0) at hv
  omega

theorem source_result_disjoint (p : Primitive a b) (i : Fin w) (j : Fin b) :
    sourceWire w p i ≠ resultWire w p j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = w + (a + p.classicalPrivate + (1 + j.val)) at hv
  omega

theorem local_result_disjoint (p : Primitive a b)
    (i : Fin (a + p.classicalPrivate)) (j : Fin b) :
    localWire w p i ≠ resultWire w p j := by
  intro h
  have hv := congrArg Fin.val h
  change w + i.val = w + (a + p.classicalPrivate + (1 + j.val)) at hv
  omega

def loadCode (p : Primitive a b) (args : Fin a → Fin w) :
    Code (width w p) p.quantumExtra :=
  Routing.copyRegister (fun i => sourceWire w p (args i)) (inputWire w p)

def initialState (p : Primitive a b) (x : Bits w) :
    Configuration (width w p) p.quantumExtra :=
  ⟨Fin.append x (fun _ => false), zeroState p.quantumExtra⟩

def loadedState (p : Primitive a b) (args : Fin a → Fin w) (x : Bits w) :
    Configuration (width w p) p.quantumExtra :=
  Routing.copyRegisterState (fun i => sourceWire w p (args i)) (inputWire w p)
    (initialState p x)

theorem loaded_source (p : Primitive a b) (args : Fin a → Fin w) (x : Bits w)
    (i : Fin w) : (loadedState p args x).classical (sourceWire w p i) = x i := by
  rw [loadedState, Routing.copyRegisterState_classical_other]
  · change Fin.append x (fun _ : Fin (privateWidth p) => false)
      (i.castAdd (privateWidth p)) = x i
    exact Fin.append_left _ _ _
  · intro j
    exact source_local_disjoint p i (j.castAdd p.classicalPrivate)

theorem loaded_restrict (p : Primitive a b) (args : Fin a → Fin w) (x : Bits w) :
    Routing.restrict (localWire w p) (loadedState p args x) =
      p.initial (fun i => x (args i)) := by
  unfold Routing.restrict Primitive.initial
  apply congrArg₂ Configuration.mk
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change (loadedState p args x).classical (inputWire w p j) = _
      rw [loadedState, Routing.copyRegisterState_classical_destination]
      · simp [initialState, sourceWire]
      · intro k j
        exact source_local_disjoint p (args k) (j.castAdd p.classicalPrivate)
    · rw [loadedState, Routing.copyRegisterState_classical_other]
      · simp [initialState, localWire]
      · intro k h
        have he := (localWire w p).injective h
        have hv := congrArg Fin.val he
        change a + j.val = k.val at hv
        omega
  · exact Routing.copyRegisterState_quantum _ _ _

def bodyCode (p : Primitive a b) (enable : Fin w) : Code (width w p) p.quantumExtra :=
  Routing.guardCode (localWire w p) (sourceWire w p enable) (scratchWire w p) p.code

def maskCode (p : Primitive a b) (enable : Fin w) : Code (width w p) p.quantumExtra :=
  Routing.maskRegister (sourceWire w p enable) (fun i => localWire w p (p.output i)) (resultWire w p)

def maskedState (p : Primitive a b) (enable : Fin w)
    (s : Configuration (width w p) p.quantumExtra) : Configuration (width w p) p.quantumExtra :=
  Routing.maskRegisterState (sourceWire w p enable)
    (fun i => localWire w p (p.output i)) (resultWire w p) s

def outputWire (w : Nat) (p : Primitive a b) : Fin (w + b) → Fin (width w p) :=
  Fin.append (sourceWire w p) (resultWire w p)

def readState (p : Primitive a b) (s : Configuration (width w p) p.quantumExtra) : Bits (w + b) :=
  fun i => s.classical (outputWire w p i)

def code (p : Primitive a b) (args : Fin a → Fin w) (enable : Fin w) :
    Code (width w p) p.quantumExtra :=
  (loadCode p args).append ((bodyCode p enable).append ((maskCode p enable).append .nil))

theorem body_source (p : Primitive a b) (args : Fin a → Fin w) (enable : Fin w)
    (x : Bits w) (path : (bodyCode p enable).Trace) (i : Fin w) :
    ((bodyCode p enable).run (loadedState p args x) path).classical (sourceWire w p i) = x i := by
  exact (Routing.guardCode_classical_other (localWire w p) (sourceWire w p enable)
    (scratchWire w p) (sourceWire w p i) p.code (loadedState p args x) path
    (source_local_disjoint p i) (source_scratch_disjoint p i)).trans (loaded_source p args x i)

theorem masked_read (p : Primitive a b) (enable : Fin w) (x : Bits w)
    (s : Configuration (width w p) p.quantumExtra)
    (source : ∀ i, s.classical (sourceWire w p i) = x i) :
    readState p (maskedState p enable s) =
      Fin.append x (fun i => x enable && s.classical (localWire w p (p.output i))) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [readState, outputWire, Fin.append_left]
    rw [maskedState, Routing.maskRegisterState_classical_other]
    · exact source j
    · exact source_result_disjoint p j
  · simp only [readState, outputWire, Fin.append_right]
    rw [maskedState, Routing.maskRegisterState_classical_destination]
    · rw [source enable]
    · intro j k
      exact local_result_disjoint p (p.output j) k
    · exact source_result_disjoint p enable

theorem code_length_le (p : Primitive a b) (args : Fin a → Fin w) (enable : Fin w) :
    (code p args enable).length ≤ 2 * a + 3 * p.code.length + 2 * b := by
  have hb := Routing.guardCode_length_le (localWire w p) (sourceWire w p enable)
    (scratchWire w p) p.code
  simp only [code, loadCode, bodyCode, maskCode, Code.length_append,
    Routing.copyRegister_length, Routing.maskRegister_length, Code.length]
  omega

theorem code_expect (p : Primitive a b) (args : Fin a → Fin w) (enable : Fin w)
    (x : Bits w) (test : Bits (w + b) → ℝ) :
    (code p args enable).expectOutput (initialState p x) (fun s => test (readState p s)) =
      if x enable then (p.law (fun i => x (args i))).expect (fun y => test (Fin.append x y))
      else test (Fin.append x (fun _ => false)) := by
  rw [code, loadCode, Routing.copyRegister_append_expectOutput]
  change ((bodyCode p enable).append ((maskCode p enable).append .nil)).expectOutput
    (loadedState p args x) _ = _
  rw [Code.expectOutput_append]
  simp only [maskCode, Routing.maskRegister_append_expectOutput, Code.expectOutput_nil,
    Routing.maskRegisterState_quantum]
  let smallTest : Configuration (a + p.classicalPrivate) p.quantumExtra → ℝ :=
    fun s => test (Fin.append x (fun i => x enable && s.classical (p.output i)))
  have hsum : (∑ path : (bodyCode p enable).Trace,
      mass ((bodyCode p enable).run (loadedState p args x) path).quantum *
        test (readState p (maskedState p enable
          ((bodyCode p enable).run (loadedState p args x) path)))) =
      (bodyCode p enable).expectOutput (loadedState p args x)
        (fun s => smallTest (Routing.restrict (localWire w p) s)) := by
    apply Finset.sum_congr rfl
    intro path _
    rw [masked_read p enable x _ (body_source p args enable x path)]
    rfl
  refine hsum.trans ?_
  change (Routing.guardCode (localWire w p) (sourceWire w p enable) (scratchWire w p) p.code).expectOutput
    (loadedState p args x) (fun s => smallTest (Routing.restrict (localWire w p) s)) = _
  rw [Routing.guardCode_expectOutput (localWire w p) (sourceWire w p enable)
    (scratchWire w p) p.code (loadedState p args x) smallTest
    (source_local_disjoint p enable) (scratch_local_disjoint p)
    (source_scratch_disjoint p enable)]
  rw [loaded_source, loaded_restrict]
  have hm : mass (loadedState p args x).quantum = 1 := by
    rw [loadedState, Routing.copyRegisterState_quantum]
    exact mass_zeroState _
  rw [hm]
  cases h : x enable
  · simp [h, smallTest]
  · simp only [↓reduceIte]
    rw [Primitive.law_expectOutput]
    simp only [smallTest, h, Bool.true_and]
    rfl

end FlatSite

/-- All classical routing, enable tests and quantum instructions are in one
flat program. No body law or admission/clock certificate is a field. -/
def flatSite {w a b : Nat} (p : Primitive a b) (args : Fin a → Fin w)
    (enable : Fin w) : Primitive w (w + b) where
  classicalPrivate := FlatSite.privateWidth p
  quantumExtra := p.quantumExtra
  code := FlatSite.code p args enable
  output := FlatSite.outputWire w p

@[simp] theorem flatSite_classicalPrivate {w a b : Nat} (p : Primitive a b)
    (args : Fin a → Fin w) (enable : Fin w) :
    (flatSite p args enable).classicalPrivate = a + p.classicalPrivate + (1 + b) := rfl

@[simp] theorem flatSite_quantumExtra {w a b : Nat} (p : Primitive a b)
    (args : Fin a → Fin w) (enable : Fin w) :
    (flatSite p args enable).quantumExtra = p.quantumExtra := rfl

theorem flatSite_code_length_le {w a b : Nat} (p : Primitive a b)
    (args : Fin a → Fin w) (enable : Fin w) :
    (flatSite p args enable).code.length ≤ 2 * a + 3 * p.code.length + 2 * b :=
  FlatSite.code_length_le p args enable

theorem flatSite_law {w a b : Nat} (p : Primitive a b) (args : Fin a → Fin w)
    (enable : Fin w) (x : Bits w) :
    (flatSite p args enable).law x =
      if x enable then (p.law (fun i => x (args i))).map (Fin.append x)
      else FiniteRealLaw.pure (Fin.append x (fun _ => false)) := by
  apply eq_of_expect_eq
  intro test
  rw [Primitive.law_expectOutput]
  change (FlatSite.code p args enable).expectOutput (FlatSite.initialState p x)
    (fun s => test (FlatSite.readState p s)) = _
  rw [FlatSite.code_expect]
  cases h : x enable <;> simp [expect_map, expect_pure]

end NuSeal.QuantumOracleBackend
