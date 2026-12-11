module

public import Statement.ScalarCCA

@[expose] public section
namespace NuSeal.OriginalScalar
open NuSeal.BatchCCA
open scoped BigOperators

abbrev n := 1024
abbrev m := 39978
abbrev bits := 256
abbrev q := 68719476767
abbrev grid := 65536
abbrev sigma := 134217

/-! The finite scalar laws from the manuscript. Products and function spaces below
give independent uniform bit slots, including the shared mask across all 256 bits. -/
def clog (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

def atanBounds (a terms : Nat) : Rat × Rat := Id.run do
  let mut power : Rat := 1/(a : Rat)
  let mut total : Rat := 0
  for i in [:terms] do
    let term := power/(2*i+1 : Nat)
    total := if i % 2 = 0 then total + term else total - term
    power := power / (a*a : Nat)
  let next := power/(2*terms+1 : Nat)
  return if terms % 2 = 0 then (total,total+next) else (total-next,total)

def normalizer (bits : Nat) : Rat × Rat :=
  let terms := (bits+23)/4+1
  let a := atanBounds 5 terms
  let c := atanBounds 239 terms
  let root (p : Rat) := (((2:Rat)^(2*bits)/(2*p)).floor.toNat).sqrt
  ((root (16*a.2-4*c.1) : Rat)/2^bits, ((root (16*a.1-4*c.2)+1 : Nat) : Rat)/2^bits)

def cdfPositive (x : Rat) (prec : Nat) : Rat × Rat := Id.run do
  let radius := max 1 x.ceil.toNat
  let terms := max (3*radius^2) (prec+clog (radius+1)+6)
  let scale : Rat := 2^(prec+radius^2+clog (64*terms)+8)
  let mut lower := (scale*x).floor
  let mut upper := (scale*x).ceil
  let mut sumLo : Int := 0
  let mut sumHi : Int := 0
  for i in [:terms] do
    if i % 2 = 0 then
      sumLo := sumLo+lower
      sumHi := sumHi+upper
    else
      sumLo := sumLo-upper
      sumHi := sumHi-lower
    let ratio := x*x*(2*i+1 : Nat)/(2*(i+1)*(2*i+3) : Nat)
    lower := ((lower : Rat)*ratio).floor
    upper := ((upper : Rat)*ratio).ceil
  let rem := (radius : Rat)/2^terms
  let c := normalizer (prec+clog (radius+1)+12)
  let lo := max 0 (1/2 + c.1 * max 0 ((sumLo : Rat)/scale-rem))
  let hi := min 1 (1/2 + c.2 * min x ((sumHi : Rat)/scale+rem))
  let mesh : Rat := 2^(prec+2)
  return (((mesh*lo).floor : Rat)/mesh, ((mesh*hi).ceil : Rat)/mesh)

def cdf (x : Rat) (prec : Nat) : Rat × Rat :=
  if x = 0 then (1/2,1/2) else if x < 0 then
    let c := cdfPositive (-x) prec
    (1-c.2,1-c.1)
  else cdfPositive x prec

/-- Ascending binary search over the signed support; equality takes the lower half. -/
def locate (accept : Int → Bool) (lo hi : Int) : Int :=
  if h : lo < hi then
    let j := (lo+hi)/2
    if accept j then locate accept lo j else locate accept (j+1) hi
  else lo
termination_by (hi-lo).toNat
decreasing_by all_goals omega

def errorValue (w : Word 1089) : Int :=
  let u := ((2*w.toNat+1 : Nat) : Rat)/2^1090
  let bound := (47*sigma : Nat)
  locate (fun j =>
    let c := cdf (((2*j+1 : Int) : Rat)/(2*sigma : Nat)) 1089
    decide (u ≤ (c.1+c.2)/2)) (-(bound : Int)) bound

def secretWeights : List (Int × Nat) :=
  (List.range 95).map fun i =>
    let j := (i : Int)-47
    let upper := (cdf (((2*j+1 : Int) : Rat)/2) 1072).1
    let lower := (cdf (((2*j-1 : Int) : Rat)/2) 1072).2
    (j, ((2:Rat)^1069*max 0 (upper-lower)).floor.toNat)

def secretWeightStep (w deficit : Nat) (entry : Int × Nat) (state : Option Int × Nat) :
    Id (ForInStep (Option Int × Nat)) :=
  let total := state.2 + entry.2 + (if entry.1 = 0 then deficit else 0)
  if w < total then .done (some entry.1, total) else .yield (none, total)

def readSecretWeights (weights : List (Int × Nat)) (mass w : Nat) : Int :=
  let deficit := mass - (weights.map Prod.snd).sum
  ((forIn (m := Id) weights (none, 0) (secretWeightStep w deficit)).1).getD 0

def secretValue (w : Word 1069) : Int :=
  readSecretWeights secretWeights (2^1069) w.toNat

abbrev ColumnTape := Word 1044 × (Fin m → Word 1069) × (Fin m → Word 12)
abbrev KeyTape := (Fin n → Fin m → Word 1109) × (Fin bits → ColumnTape)
abbrev EncryptionTape := (Fin n → Word 1093) × (Fin (m+bits) → Word 1089) × (Fin (m+bits) → Word 1094)
abbrev Secret := Fin bits → Fin m → Int
abbrev PublicKey := (Fin n → Fin m → Fin q) × (Fin n → Fin bits → Fin q)
abbrev Cipher := Fin (m+bits) → Word 16

set_option exponentiation.threshold 2048 in
def keygen (w : KeyTape) : PublicKey × Secret :=
  let A := fun i j => residueWord (q := q) (l := 1109) (by decide : 0 < q) (w.1 i j).toFin
  let X := fun j => sampleColumn (k := 12) (w := 1044) 1600 (w.2 j).1.toFin
    (fun i => secretValue ((w.2 j).2.1 i)) (fun i => ((w.2 j).2.2 i).toFin)
  let U := fun i j => ⟨((∑ l, ((A i l).val : Int)*X j l) % q).toNat % q, Nat.mod_lt _ (by decide : 0 < q)⟩
  ((A,U),X)

/-- Grid quantization including wraparound at index 65536. -/
def roundGrid (a : Nat) (word : Word 1094) : Word 16 :=
  let pa := grid*a
  BitVec.ofNat 16 (pa/q + (if word.toNat % q < pa % q then 1 else 0))

def encrypt (pk : PublicKey) (msg : Word bits) (tape : EncryptionTape) : Cipher := fun j =>
  let col (i : Fin n) := if h : j.val < m then (pk.1 i ⟨j.val,h⟩).val
    else (pk.2 i ⟨j.val-m,by have := j.isLt; omega⟩).val
  let maskSum : Nat := ∑ i, col i * ((tape.1 i).toNat % q)
  let shift : Nat := if m ≤ j.val ∧ msg.getLsbD (j.val-m) = true then (q-1)/2 else 0
  let a := (((maskSum : Int)+errorValue (tape.2.1 j)+shift) % q).toNat
  roundGrid a (tape.2.2 j)

def decode (x : Secret) (c : Cipher) : Option (Word bits) :=
  let dist (a : Int) := min (a % (grid*q)) ((-a) % (grid*q))
  let output (j : Fin bits) :=
    let val := ((c ⟨m+j.val,by have := j.isLt; omega⟩).toNat : Int) -
      ∑ i, x j i * (c ⟨i.val,by have := i.isLt; omega⟩).toNat
    let w := (q : Int)*(val % grid)
    decide (dist (w-(grid*((q-1)/2) : Nat)) < dist w)
  some ((BitVec.ofBoolListLE (List.ofFn output)).cast (List.length_ofFn ..))

/-- Original fixed-profile corollary. The two analytical input inequalities are
Lemmas 2 and 3 of the manuscript, for these particular tapes and algorithms. -/
def CCA2Profile : Prop :=
  ∀ {A : Type} [Fintype A] [Nonempty A] {Q D : Nat}
    (adv : PublicKey → A → Game EncryptionTape Cipher bits bits false Q D) (lweGap : ℝ),
    (∀ w s, (mean fun t : EncryptionTape => indicator (decide
       (decode (keygen w).2 (encrypt (keygen w).1 s t) ≠ some s))) ≤ 1/(2:ℝ)^273) →
    |cpaBranch (fun w => (keygen w).1) encrypt adv false -
      cpaBranch (fun w => (keygen w).1) encrypt adv true| ≤ 2*lweGap + 774/(2:ℝ)^1044 →
    |realWin keygen encrypt decode adv - 1/2| ≤
      2*lweGap + 774/(2:ℝ)^1044 + ((Q:ℝ)+D)/(2:ℝ)^256 + Q/(2:ℝ)^273

end NuSeal.OriginalScalar
