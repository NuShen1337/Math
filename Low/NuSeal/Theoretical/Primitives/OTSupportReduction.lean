import Theoretical.Circuits.CircuitOT
import Theoretical.Circuits.UniversalNandCoverage

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# The circuit-description support language and its receiver experiment

A first-message circuit description is public supportInstance data (or nonuniform
advice). The certificate is only the receiver tape. The common checker validates
its arities, capacity and every raw one-hot NAND descriptor before comparing
all output bits. This is not a claim that an arbitrary nonuniform support
language, with its circuit description omitted, is uniform NP.

The probability theorems use complete real-weight output laws. The receiver
sees only the challenge key and the source solver's output; it never sees the
challenge receiver tape. The support-to-source map and its YES/NO correctness
remain explicit obligations until an actual NP-to-source construction is given.
-/
namespace NuSeal.OTSupportReduction
open FiniteRealLaw UniversalNand GarblingCircuit

abbrev Bits (n : Nat) := Fin n → Bool

/-- A typed gate-capacity cast changes no descriptor or evaluation. -/
def castCode {n t u : Nat} (h : t = u) (c : Code n t) : Code n u := h ▸ c

@[simp] theorem castCode_eval {n t u : Nat} (h : t = u) (c : Code n t)
    (x : Bits n) : (castCode h c).eval x = c.eval x := by subst u; rfl

/-- An actual multi-output circuit is serialized at the declared public cap.
The same graph is used for each coordinate, with a separate designated output. -/
def boundedCode {n k cap : Nat} (f : Bounded n k cap) (i : Fin k) : Code n cap :=
  castCode (Nat.add_sub_of_le f.property)
    ((Code.ofProgram f.val.program (f.val.output i)).pad (cap - f.val.gates))

@[simp] theorem boundedCode_eval {n k cap : Nat} (f : Bounded n k cap)
    (i : Fin k) (x : Bits n) : (boundedCode f i).eval x = f.val.eval x i := by
  simp [boundedCode, NandArithmetic.Circuit.eval]

/-- The header is checked, not trusted. The typed bit arrays give a fixed-width
capacity envelope; malformed selector bits still belong to this input type. -/
structure Instance (r k cap : Nat) where
  tapeWidth : Nat
  keyWidth : Nat
  gateCapacity : Nat
  code : Fin k → Bits (descriptionBits (1 + r) cap)
  key : Bits k

def Instance.headerValid {r k cap : Nat} (x : Instance r k cap) : Bool :=
  decide (x.tapeWidth = r ∧ x.keyWidth = k ∧ x.gateCapacity = cap)

def Instance.codeValid {r k cap : Nat} (x : Instance r k cap) : Bool :=
  (List.finRange k).all (fun i => (Descriptor.ofBits (x.code i)).valid)

/-- Uniform bounded loop over the supplied circuit descriptions, not an oracle
for support membership. The choice bit is pinned to zero. -/
def verify {r k cap : Nat} (x : Instance r k cap) (tape : Bits r) : Bool :=
  x.headerValid && x.codeValid && (List.finRange k).all (fun i =>
    (Descriptor.ofBits (x.code i)).eval
      (Fin.append (fun _ : Fin 1 => false) tape) == x.key i)

def Member {r k cap : Nat} (x : Instance r k cap) : Prop :=
  ∃ tape : Bits r, verify x tape = true

theorem verify_iff {r k cap : Nat} (x : Instance r k cap) (tape : Bits r) :
    verify x tape = true ↔
      (x.tapeWidth = r ∧ x.keyWidth = k ∧ x.gateCapacity = cap) ∧
      (∀ i, (Descriptor.ofBits (x.code i)).valid = true) ∧
      (∀ i, (Descriptor.ofBits (x.code i)).eval
        (Fin.append (fun _ : Fin 1 => false) tape) = x.key i) := by
  simp [verify, Instance.headerValid, Instance.codeValid, List.all_eq_true,
    Bool.and_eq_true, and_assoc]

theorem reject_header {r k cap : Nat} (x : Instance r k cap) (tape : Bits r)
    (h : x.headerValid = false) : verify x tape = false := by simp [verify, h]

theorem reject_invalid_code {r k cap : Nat} (x : Instance r k cap) (tape : Bits r)
    (i : Fin k) (h : (Descriptor.ofBits (x.code i)).valid = false) :
    verify x tape = false := by
  apply Bool.eq_false_iff.mpr
  intro hv
  have hi := ((verify_iff x tape).mp hv).2.1 i
  simp [h] at hi

/-- Known first-message syntax, included explicitly with each public key. -/
def supportInstance {r k cap : Nat} (f : Bounded (1 + r) k cap) (key : Bits k) :
    Instance r k cap :=
  ⟨r, k, cap, fun i => (boundedCode f i).serialize.bits, key⟩

@[simp] theorem verify_instance_iff {r k cap : Nat} (f : Bounded (1 + r) k cap)
    (key : Bits k) (tape : Bits r) :
    verify (supportInstance f key) tape = true ↔ first f false tape = key := by
  rw [verify_iff]
  simp [supportInstance, first, Code.serialize_eval, funext_iff]

@[simp] theorem member_instance_iff {r k cap : Nat} (f : Bounded (1 + r) k cap)
    (key : Bits k) : Member (supportInstance f key) ↔ key ∈ Set.range (first f false) := by
  unfold Member
  simp only [verify_instance_iff, Set.mem_range]

theorem choice_zero_member {r k cap : Nat} (f : Bounded (1 + r) k cap)
    (tape : Bits r) : Member (supportInstance f (first f false tape)) :=
  ⟨tape, (verify_instance_iff ..).mpr rfl⟩

/-- Primitive sender security below one separates the two actual images. -/
theorem choice_one_not_member {r k cap : Nat} {ST V : Type*}
    [Fintype ST] [Nonempty ST] [Fintype V]
    (ot : CircuitOT r k cap ST V) (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.toOT.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver))
    (tape : Bits r) : ¬ Member (supportInstance ot.firstCircuit (ot.toOT.first true tape)) := by
  rintro ⟨tape0, htape0⟩
  exact ot.toOT.first_messages_separated allowed rho hsecurity hrho hdecoder tape0 tape
    ((verify_instance_iff ..).mp htape0)

/-- Honest challenge keys have the full pushforward law, without conditioning. -/
noncomputable def challengeLaw {RT K : Type*} [Fintype RT] [Fintype K]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K) (choice : Bool) :
    FiniteRealLaw K := tapeLaw.map (firstMessage choice)

/-- Actual classical-output receiver experiment: challenge key, then solver
output. The solver may depend arbitrarily on the challenge key. -/
noncomputable def experiment {RT K Out : Type*}
    [Fintype RT] [Fintype K] [Fintype Out]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (run : K → FiniteRealLaw Out) (choice : Bool) : FiniteRealLaw (K × Out) :=
  (challengeLaw tapeLaw firstMessage choice).joint run

/-- The receiver runs the source solver then checks the original source output. -/
def test {K Source Out : Type*} (reduce : K → Source)
    (originalCheck : Source → Out → Bool) (out : K × Out) : Bool :=
  originalCheck (reduce out.1) out.2

noncomputable def acceptance {RT K Source Out : Type*}
    [Fintype RT] [Fintype K] [Fintype Out]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (reduce : K → Source) (solve : Source → FiniteRealLaw Out)
    (originalCheck : Source → Out → Bool) (choice : Bool) : ℝ :=
  (experiment tapeLaw firstMessage (fun key => solve (reduce key)) choice).testAcceptance
    (test reduce originalCheck)

/-- This gap is a difference of actual acceptance probabilities, not an
assumed scalar advantage and not the half-normalized guessing advantage. -/
noncomputable def receiverGap {RT K Source Out : Type*}
    [Fintype RT] [Fintype K] [Fintype Out]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (reduce : K → Source) (solve : Source → FiniteRealLaw Out)
    (originalCheck : Source → Out → Bool) : ℝ :=
  acceptance tapeLaw firstMessage reduce solve originalCheck false -
    acceptance tapeLaw firstMessage reduce solve originalCheck true

theorem acceptance_eq_expect {RT K Source Out : Type*}
    [Fintype RT] [Fintype K] [Fintype Out]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (reduce : K → Source) (solve : Source → FiniteRealLaw Out)
    (originalCheck : Source → Out → Bool) (choice : Bool) :
    acceptance tapeLaw firstMessage reduce solve originalCheck choice =
      tapeLaw.expect (fun tape =>
        (solve (reduce (firstMessage choice tape))).testAcceptance
          (originalCheck (reduce (firstMessage choice tape)))) := by
  unfold acceptance testAcceptance experiment challengeLaw
  rw [prob_joint, expect_map]
  rfl

theorem acceptance_false_lower {RT K Source Out : Type*}
    [Fintype RT] [Fintype K] [Fintype Out]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (reduce : K → Source) (solve : Source → FiniteRealLaw Out)
    (originalCheck : Source → Out → Bool) (Yes : Source → Prop) (rate : ℝ)
    (hmap : ∀ tape, Yes (reduce (firstMessage false tape)))
    (hsolver : ∀ source, Yes source → rate ≤
      (solve source).testAcceptance (originalCheck source)) :
    rate ≤ acceptance tapeLaw firstMessage reduce solve originalCheck false := by
  rw [acceptance_eq_expect]
  have h := tapeLaw.expect_mono (fun tape => hsolver _ (hmap tape))
  simpa only [expect_const] using h

theorem acceptance_true_zero {RT K Source Out : Type*}
    [Fintype RT] [Fintype K] [Fintype Out]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (reduce : K → Source) (solve : Source → FiniteRealLaw Out)
    (originalCheck : Source → Out → Bool) (No : Source → Prop)
    (hmap : ∀ tape, No (reduce (firstMessage true tape)))
    (hcheck : ∀ source, No source → ∀ out, originalCheck source out = false) :
    acceptance tapeLaw firstMessage reduce solve originalCheck true = 0 := by
  rw [acceptance_eq_expect]
  have hzero : ∀ tape,
      (solve (reduce (firstMessage true tape))).testAcceptance
        (originalCheck (reduce (firstMessage true tape))) = 0 := by
    intro tape
    unfold testAcceptance prob
    have heq : indicator (fun out => originalCheck (reduce (firstMessage true tape)) out = true) =
        (fun _ => (0 : ℝ)) := by
      funext out
      simp [indicator, hcheck _ (hmap tape) out]
    rw [heq, expect_const]
  simp only [hzero, expect_const]

/-- Elementary reduction-to-solver composition proves the constant gap. YES
completeness and NO rejection are separate map/check obligations, with no
security conclusion or constant gap hidden in their statement. -/
theorem receiverGap_lower {RT K Source Out : Type*}
    [Fintype RT] [Fintype K] [Fintype Out]
    (tapeLaw : FiniteRealLaw RT) (firstMessage : Bool → RT → K)
    (reduce : K → Source) (solve : Source → FiniteRealLaw Out)
    (originalCheck : Source → Out → Bool) (Yes No : Source → Prop) (rate : ℝ)
    (hyes : ∀ tape, Yes (reduce (firstMessage false tape)))
    (hno : ∀ tape, No (reduce (firstMessage true tape)))
    (hsolver : ∀ source, Yes source → rate ≤
      (solve source).testAcceptance (originalCheck source))
    (hcheck : ∀ source, No source → ∀ out, originalCheck source out = false) :
    rate ≤ receiverGap tapeLaw firstMessage reduce solve originalCheck := by
  unfold receiverGap
  rw [acceptance_true_zero tapeLaw firstMessage reduce solve originalCheck No hno hcheck,
    sub_zero]
  exact acceptance_false_lower tapeLaw firstMessage reduce solve originalCheck Yes rate hyes hsolver

end NuSeal.OTSupportReduction
