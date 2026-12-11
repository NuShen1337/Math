module

public import Statement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace NuSeal.BatchCCA

open scoped BigOperators
abbrev Word := BitVec
def wordEquiv (n : Nat) : Word n ≃ Fin (2^n) :=
  ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
instance (n : Nat) : Fintype (Word n) := Fintype.ofEquiv _ (wordEquiv n).symm
@[simp] theorem card_word (n : Nat) : Fintype.card (Word n) = 2^n :=
  (Fintype.card_congr (wordEquiv n)).trans (Fintype.card_fin _)
abbrev Base (T : Type) (b τ : Nat) := T × Word τ × Word b
abbrev Header (b τ : Nat) := Word τ × Word b × Word τ
abbrev Cells (b τ : Nat) := List ((Word b × Word b) × Word τ)
abbrev Rows (T : Type) (b τ : Nat) := List (Word b × Base T b τ)

noncomputable def mean {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

def lookup {K V : Type} [DecidableEq K] (k : K) : List (K × V) → Option V
  | [] => none
  | (a,v)::xs => if k = a then some v else lookup k xs

inductive Request (b : Nat) where
  | coins | confirm | pad | tag (masked : Word b)
abbrev Reply (T : Type) (b τ : Nat) := Sum T (Sum (Word τ) (Word b))

/-- A bounded classical two-stage adversary after fixing its private coins. The
challenge node changes the phase. Its continuation retains all prior answers. -/
inductive Game (T C : Type) (b τ : Nat) : Bool → Nat → Nat → Type where
  | done {p q d} (answer : Bool) : Game T C b τ p q d
  | ask {p q d} (s : Word b) (r : Request b) (k : Reply T b τ → Game T C b τ p q d) :
      Game T C b τ p (q+1) d
  | decrypt {p q d} (c : Packet C b τ) (k : Option (Word b) → Game T C b τ p q d) :
      Game T C b τ p q (d+1)
  | challenge {q d} (m₀ m₁ : Word b) (k : Packet C b τ → Game T C b τ true q d) :
      Game T C b τ false q d

variable {T C : Type} {b τ : Nat}
abbrev CoreEnc (T C : Type) (b : Nat) := Word b → T → C
abbrev CoreDec (C : Type) (b : Nat) := C → Option (Word b)

def pick (β : Bool) (u v : Word b) := if β then v else u

def answer (s : Word b) (row : Base T b τ) (tag : (Word b × Word b) → Word τ) :
    Request b → Reply T b τ
  | .coins => .inl row.1
  | .confirm => .inr (.inl row.2.1)
  | .pad => .inr (.inr row.2.2)
  | .tag y => .inr (.inl (tag (s,y)))

def headerPacket (core : C) (h : Header b τ) : Packet C b τ :=
  ⟨core,h.1,h.2.1,h.2.2⟩

def honest (enc : CoreEnc T C b) (base : Word b → Base T b τ)
    (tag : (Word b × Word b) → Word τ) (star m : Word b) : Packet C b τ :=
  sealPacket (fun s => enc s (base s).1) (fun s => (base s).2.1) (fun s => (base s).2.2)
    (fun s y => tag (s,y)) star m

def actualOpen [DecidableEq C] (enc : CoreEnc T C b) (dec : CoreDec C b)
    (base : Word b → Base T b τ) (tag : (Word b × Word b) → Word τ)
    (ban : Option (Packet C b τ)) (c : Packet C b τ) : Option (Word b) :=
  if ban = some c then none else
    openPacket (fun s => enc s (base s).1) dec (fun s => (base s).2.1) (fun s => (base s).2.2)
      (fun s y => tag (s,y)) c

def realRun [DecidableEq C] (enc : CoreEnc T C b) (dec : CoreDec C b)
    (base : Word b → Base T b τ) (tag : (Word b × Word b) → Word τ) (star : Word b) (β : Bool)
    {p q d} (g : Game T C b τ p q d) (ban : Option (Packet C b τ)) : Bool :=
  match g with
  | .done v => v
  | .ask s r k => realRun enc dec base tag star β (k (answer s (base s) tag r)) ban
  | .decrypt c k => realRun enc dec base tag star β (k (actualOpen enc dec base tag ban c)) ban
  | .challenge u v k =>
    let c := honest enc base tag star (pick β u v)
    realRun enc dec base tag star β (k c) (some c)

/-- The simulator samples ordinary finite words on demand. It has no decryption key. -/
inductive Draw (T : Type) (b τ : Nat) (R : Type) : Type where
  | ret (r : R)
  | row (k : Base T b τ → Draw T b τ R)
  | tag (k : Word τ → Draw T b τ R)
  | header (k : Header b τ → Draw T b τ R)

noncomputable def ev {R : Type} [Fintype T] (pay : R → ℝ) : Draw T b τ R → ℝ
  | .ret r => pay r
  | .row k => mean fun v => ev pay (k v)
  | .tag k => mean fun v => ev pay (k v)
  | .header k => mean fun v => ev pay (k v)

def readTag {R : Type} (z : Cells b τ) (key : Word b × Word b)
    (k : Word τ → Cells b τ → Draw T b τ R) : Draw T b τ R :=
  match lookup key z with
  | some v => k v z
  | none => .tag fun v => k v ((key,v)::z)

def simAnswer {R : Type} (s : Word b) (row : Base T b τ) (z : Cells b τ)
    (req : Request b) (k : Reply T b τ → Cells b τ → Draw T b τ R) : Draw T b τ R :=
  match req with
  | .coins => k (.inl row.1) z
  | .confirm => k (.inr (.inl row.2.1)) z
  | .pad => k (.inr (.inr row.2.2)) z
  | .tag y => readTag z (s,y) fun a z' => k (.inr (.inl a)) z'

def candidate [DecidableEq C] (enc : CoreEnc T C b) (c : Packet C b τ) (rows : Rows T b τ) :=
  rows.find? fun e => decide (enc e.1 e.2.1 = c.core ∧ e.2.2.1 = c.confirmation)

abbrev Out (b : Nat) := Bool × List (Word b)

def sim [DecidableEq C] (enc : CoreEnc T C b) (challengeCore : C)
    {p q d} (g : Game T C b τ p q d) (rows : Rows T b τ) (z : Cells b τ)
    (ban : Option (Packet C b τ)) : Draw T b τ (Out b) :=
  match g with
  | .done v => .ret (v,rows.map Prod.fst)
  | .ask s r k =>
    match lookup s rows with
    | some row => simAnswer s row z r fun reply z' => sim enc challengeCore (k reply) rows z' ban
    | none => .row fun row => simAnswer s row z r fun reply z' =>
        sim enc challengeCore (k reply) ((s,row)::rows) z' ban
  | .decrypt c k =>
    if ban = some c then sim enc challengeCore (k none) rows z ban else
    match candidate enc c rows with
    | none => sim enc challengeCore (k none) rows z ban
    | some (s,row) => readTag z (s,c.masked) fun a z' =>
        sim enc challengeCore (k (if c.auth = a then some (c.masked ^^^ row.2.2) else none)) rows z' ban
  | .challenge _ _ k => .header fun h =>
    let c := headerPacket challengeCore h
    sim enc challengeCore (k c) rows z (some c)

def hit (s : Word b) (out : Out b) := NuSeal.indicator (decide (s ∈ out.2))

noncomputable def realBranch {K A : Type} [Fintype K] [Fintype A] [Fintype T] [DecidableEq C]
    {PK SK : Type} (keys : K → PK × SK) (enc : PK → CoreEnc T C b) (dec : SK → CoreDec C b)
    {Q D} (adv : PK → A → Game T C b τ false Q D) (β : Bool) : ℝ :=
  mean fun w : K => mean fun a : A => mean fun s : Word b =>
    mean fun base : Word b → Base T b τ => mean fun tag : (Word b × Word b) → Word τ =>
      NuSeal.indicator (realRun (enc (keys w).1) (dec (keys w).2) base tag s β (adv (keys w).1 a) none)

/-- Winning probability with a fair challenge bit and independent key, adversary and oracle tapes. -/
noncomputable def realWin {K A PK SK : Type} [Fintype K] [Fintype A] [Fintype T] [DecidableEq C]
    (keys : K → PK × SK) (enc : PK → CoreEnc T C b) (dec : SK → CoreDec C b)
    {Q D} (adv : PK → A → Game T C b τ false Q D) : ℝ :=
  mean fun β : Bool => mean fun w : K => mean fun a : A => mean fun s : Word b =>
    mean fun u : Word b → Base T b τ => mean fun t : (Word b × Word b) → Word τ =>
      indicator (realRun (enc (keys w).1) (dec (keys w).2) u t s β (adv (keys w).1 a) none == β)

/-- Acceptance of a single-batch CPA test. It submits two independently sampled
seeds, receives one core ciphertext, and checks the first seed against the list. -/
noncomputable def cpaBranch {K A PK : Type} [Fintype K] [Fintype A] [Fintype T] [DecidableEq C]
    (pub : K → PK) (enc : PK → CoreEnc T C b) {Q D}
    (adv : PK → A → Game T C b τ false Q D) (β : Bool) : ℝ :=
  mean fun w : K => mean fun a : A => mean fun s₀ : Word b => mean fun s₁ : Word b =>
    mean fun tape : T => ev (hit s₀) (sim (enc (pub w)) (enc (pub w) (pick β s₀ s₁) tape)
      (adv (pub w) a) [] [] none)

noncomputable def commonEval {K A PK : Type} [Fintype K] [Fintype A] [Fintype T] [DecidableEq C]
    (pub : K → PK) (enc : PK → CoreEnc T C b) {Q D}
    (adv : PK → A → Game T C b τ false Q D) (pay : Word b → Out b → ℝ) : ℝ :=
  mean fun w : K => mean fun a : A => mean fun s : Word b => mean fun t : T =>
    ev (pay s) (sim (enc (pub w)) (enc (pub w) s t) (adv (pub w) a) [] [] none)

/-- Absolute distance from the bit-independent public simulation in either branch. -/
def AdaptiveCoupling : Prop :=
  ∀ {T C K A PK SK : Type} [Fintype T] [Nonempty T] [DecidableEq C]
    [Fintype K] [Nonempty K] [Fintype A] [Nonempty A] {b τ Q D : Nat}
    (keys : K → PK × SK) (enc : PK → CoreEnc T C b) (dec : SK → CoreDec C b)
    (adv : PK → A → Game T C b τ false Q D) (δ : ℝ),
    0 ≤ δ → (∀ w s, (mean fun t : T => indicator (decide
      (dec (keys w).2 (enc (keys w).1 s t) ≠ some s))) ≤ δ) →
    ∀ β, let pub := fun w => (keys w).1
         |realBranch keys enc dec adv β - commonEval pub enc adv (fun _ o => indicator o.1)| ≤
           commonEval pub enc adv hit + (Q:ℝ)*δ + D/(2:ℝ)^τ

def SingleBatchReduction : Prop :=
  ∀ {T C K A PK : Type} [Fintype T] [Nonempty T] [DecidableEq C]
    [Fintype K] [Nonempty K] [Fintype A] [Nonempty A] {b τ Q D : Nat}
    (pub : K → PK) (enc : PK → CoreEnc T C b) (adv : PK → A → Game T C b τ false Q D),
    commonEval pub enc adv hit ≤ |cpaBranch pub enc adv false - cpaBranch pub enc adv true| + Q/(2:ℝ)^b

def AdaptiveCCA2 : Prop :=
  ∀ {T C K A PK SK : Type} [Fintype T] [Nonempty T] [DecidableEq C]
    [Fintype K] [Nonempty K] [Fintype A] [Nonempty A] {b τ Q D : Nat}
    (keys : K → PK × SK) (enc : PK → CoreEnc T C b) (dec : SK → CoreDec C b)
    (adv : PK → A → Game T C b τ false Q D) (δ : ℝ),
    0 ≤ δ → (∀ w s, (mean fun t : T => indicator (decide
      (dec (keys w).2 (enc (keys w).1 s t) ≠ some s))) ≤ δ) →
    let pub := fun w => (keys w).1
    |realWin keys enc dec adv - 1/2| ≤
      |cpaBranch pub enc adv false - cpaBranch pub enc adv true| + Q/(2:ℝ)^b + (Q:ℝ)*δ + D/(2:ℝ)^τ

end NuSeal.BatchCCA
