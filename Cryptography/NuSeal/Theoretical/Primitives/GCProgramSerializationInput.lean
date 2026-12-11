import Theoretical.Primitives.GCProgramSerializationGenerator

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Ordinary dynamic garbling data and the actual C_KE constant computation

The single input word contains branch, mask, both image columns, tags, selected
tapes, a canonical constant result, and selected label bits. The computed
variant obtains its result by physically evaluating the fixed public C_KE DAG.
-/
namespace NuSeal.GCProgramSerialization
open NandArithmetic GarblingCircuit

def dataLength (a r k : Nat) : Nat := 1+(a+(a*(2*k)+(a+(a*r+(2+a)))))

def dataSeed (a r k : Nat) : Fin (dataLength a r k) := ⟨0, by unfold dataLength; omega⟩

def branchSlot (a r k : Nat) : Fin (dataLength a r k) :=
  (0 : Fin 1).castAdd (a+(a*(2*k)+(a+(a*r+(2+a)))))
def maskSlot {a : Nat} (r k : Nat) (i : Fin a) : Fin (dataLength a r k) :=
  (i.castAdd (a*(2*k)+(a+(a*r+(2+a))))).natAdd 1
def imageSlot {a k : Nat} (r : Nat) (i : Fin a) (b : Bool) (j : Fin k) :
    Fin (dataLength a r k) :=
  (((finProdFinEquiv (i, finProdFinEquiv ((if b then (1 : Fin 2) else 0),j))).castAdd
    (a+(a*r+(2+a)))).natAdd a).natAdd 1
def tagSlot {a : Nat} (r k : Nat) (i : Fin a) : Fin (dataLength a r k) :=
  (((i.castAdd (a*r+(2+a))).natAdd (a*(2*k))).natAdd a).natAdd 1
def selectedSlot {a r : Nat} (k : Nat) (i : Fin a) (j : Fin r) : Fin (dataLength a r k) :=
  ((((finProdFinEquiv (i,j)).castAdd (2+a)).natAdd a).natAdd (a*(2*k))).natAdd a |>.natAdd 1
def resultSlot (a r k : Nat) (j : Fin 2) : Fin (dataLength a r k) :=
  (((((j.castAdd a).natAdd (a*r)).natAdd a).natAdd (a*(2*k))).natAdd a).natAdd 1
def inputSlot {a : Nat} (r k : Nat) (i : Fin a) : Fin (dataLength a r k) :=
  (((((i.natAdd 2).natAdd (a*r)).natAdd a).natAdd (a*(2*k))).natAdd a).natAdd 1

/-- A full ordinary bit serialization of data, not of a target circuit. -/
def dataBits {a r k : Nat} (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) : Bits (dataLength a r k) :=
  Fin.append (fun _ : Fin 1 => branch) (Fin.append mask
    (Fin.append (fun p => images (finProdFinEquiv.symm p).1
      ((finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1.val == 1)
      (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2)
    (Fin.append tags (Fin.append (fun p => selected (finProdFinEquiv.symm p).1
      (finProdFinEquiv.symm p).2) (Fin.append (KESelectorCircuit.encodeOutput result) input)))))

/-- All fields except the optional computed result are literal input routing. -/
def ordinaryControls (a r k : Nat) : Controls (dataLength a r k) a r k where
  branch := Circuit.select (fun _ => branchSlot a r k)
  mask i := Circuit.select (fun _ => maskSlot r k i)
  images i b j := Circuit.select (fun _ => imageSlot r i b j)
  tags i := Circuit.select (fun _ => tagSlot r k i)
  selected i := Circuit.select (selectedSlot k i)
  result := Circuit.select (resultSlot a r k)

@[simp] theorem ordinaryControls_branch {a r k : Nat} (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) :
    (ordinaryControls a r k).branch.eval (dataBits branch mask images tags selected result input) 0 = branch := by
  simp [ordinaryControls, dataBits, branchSlot]

@[simp] theorem ordinaryControls_mask {a r k : Nat} (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) (i : Fin a) :
    ((ordinaryControls a r k).mask i).eval (dataBits branch mask images tags selected result input) 0 = mask i := by
  simp [ordinaryControls, dataBits, maskSlot]

@[simp] theorem ordinaryControls_images {a r k : Nat} (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) (i : Fin a) (b : Bool) (j : Fin k) :
    ((ordinaryControls a r k).images i b j).eval
      (dataBits branch mask images tags selected result input) 0 = images i b j := by
  simp only [ordinaryControls, Circuit.eval_select, Function.comp_apply, dataBits, imageSlot,
    Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]
  cases b <;> rfl

@[simp] theorem ordinaryControls_tags {a r k : Nat} (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) (i : Fin a) :
    ((ordinaryControls a r k).tags i).eval (dataBits branch mask images tags selected result input) 0 = tags i := by
  simp [ordinaryControls, dataBits, tagSlot]

@[simp] theorem ordinaryControls_selected {a r k : Nat} (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) (i : Fin a) :
    ((ordinaryControls a r k).selected i).eval
      (dataBits branch mask images tags selected result input) = selected i := by
  funext j
  simp only [ordinaryControls, Circuit.eval_select, Function.comp_apply, dataBits, selectedSlot,
    Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]

@[simp] theorem ordinaryControls_result {a r k : Nat} (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) :
    (ordinaryControls a r k).result.eval (dataBits branch mask images tags selected result input) =
      KESelectorCircuit.encodeOutput result := by
  funext j
  simp [ordinaryControls, dataBits, resultSlot]

@[simp] theorem ordinaryControls_program {a r k cg : Nat} (c : OptionCircuit a cg)
    (branch : Bool) (mask : Bits a) (images : Fin a → Bool → Bits k) (tags : Bits a)
    (selected : Fin a → Bits r) (result : Option Bool) (input : Bits a) :
    (ordinaryControls a r k).program c (dataBits branch mask images tags selected result input) =
      if branch then .image c mask images else .guard result tags selected := by
  simp [Controls.program]

/-- Actual C_KE evaluation of selected label bits, with no free result oracle. -/
def computedControls {a r k cg : Nat} (c : OptionCircuit a cg) :
    Controls (dataLength a r k) a r k :=
  { ordinaryControls a r k with result := c.val.val.relabel (inputSlot r k) }

@[simp] theorem computedControls_result {a r k cg : Nat} (c : OptionCircuit a cg)
    (branch : Bool) (mask : Bits a) (images : Fin a → Bool → Bits k) (tags : Bits a)
    (selected : Fin a → Bits r) (result : Option Bool) (input : Bits a) :
    (computedControls (r := r) (k := k) c).result.eval
      (dataBits branch mask images tags selected result input) = c.val.val.eval input := by
  rw [computedControls, Circuit.eval_relabel]
  congr 1
  funext i
  simp [dataBits, inputSlot]

@[simp] theorem computedControls_program {a r k cg : Nat} (c : OptionCircuit a cg)
    (branch : Bool) (mask : Bits a) (images : Fin a → Bool → Bits k) (tags : Bits a)
    (selected : Fin a → Bits r) (result : Option Bool) (input : Bits a) :
    (computedControls c).program c (dataBits branch mask images tags selected result input) =
      if branch then .image c mask images else .guard (evaluateOption c input) tags selected := by
  unfold Controls.program
  change (show OptionSyntax a r k cg from if (ordinaryControls a r k).branch.eval _ 0 then
    .image c (fun i => ((ordinaryControls a r k).mask i).eval _ 0)
      (fun i b j => ((ordinaryControls a r k).images i b j).eval _ 0)
    else .guard (KESelectorCircuit.parseOutput ((computedControls c).result.eval _))
      (fun i => ((ordinaryControls a r k).tags i).eval _ 0)
      (fun i => ((ordinaryControls a r k).selected i).eval _)) = _
  simp [evaluateOption]

/-- Exact original description for arbitrary supplied constant-result branches. -/
theorem ordinaryGenerator_exact {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) :
    (generator (ordinaryControls a r k) (dataSeed a r k) f c).eval
      (dataBits branch mask images tags selected result input) =
    description (optionCode f (if branch then .image c mask images else .guard result tags selected)) := by
  rw [generator_exact, ordinaryControls_program]

/-- The dummy branch's constant is physically computed using the original C_KE DAG. -/
theorem computedGenerator_exact {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) (branch : Bool) (mask : Bits a)
    (images : Fin a → Bool → Bits k) (tags : Bits a) (selected : Fin a → Bits r)
    (result : Option Bool) (input : Bits a) :
    (generator (computedControls c) (dataSeed a r k) f c).eval
      (dataBits branch mask images tags selected result input) =
    description (optionCode f (if branch then .image c mask images
      else .guard (evaluateOption c input) tags selected)) := by
  rw [generator_exact, computedControls_program]

end NuSeal.GCProgramSerialization
