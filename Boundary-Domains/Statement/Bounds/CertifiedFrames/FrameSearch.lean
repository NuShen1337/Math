import Statement.Bounds.CertifiedFrames.SignedBrackets

/-! # A finite pivot trace, its rational tests and the search for an accepted trace -/

namespace BoundaryDomains.Bounds.FrameCode

abbrev Grid (d r : ℕ) := Fin d → Fin r → Sample

abbrev Trail (d r : ℕ) := Fin r → Fin d × ℕ

variable {d r : ℕ}

def factorColumn (A : Grid d d) (i : Fin d) (j : ℕ) (v : Fin d) : Sample :=
  product (positiveRoot (reciprocal (A i i) j)) (A v i)

def eliminate (A : Grid d d) (i : Fin d) (j : ℕ) : Grid d d :=
  fun u v => difference (A u v)
    (product (reciprocal (A i i) j) (product (A u i) (A v i)))

def prepend (w : Fin d → Sample) (B : Grid d r) : Grid d (r+1) :=
  fun v => Fin.cons (w v) (B v)

def sweep : (r : ℕ) → Grid d d → Trail d r → Option (Grid d r)
  | 0, _, _ => some (fun _ i => Fin.elim0 i)
  | r+1, A, t =>
    let i := (t 0).1
    let j := (t 0).2
    if 0 < lower (A i i) j then
      (sweep r (eliminate A i j) (fun u => t u.succ)).map (prepend (factorColumn A i j))
    else none

def trial (r : ℕ) (A : Grid d d) (n : ℕ) : Option (Grid d r) :=
  (Encodable.decode (α := Trail d r) n).bind (sweep r A)

def Ready (r : ℕ) (A : Grid d d) : Prop :=
  ∃ n, (trial r A n).isSome = true

def frame (A : Grid d d) (h : Ready r A) : Grid d r :=
  (trial r A (Nat.find h)).get (Nat.find_spec h)

def oracle (C : Fin d → Fin d → Isolator.Data) : Grid d d :=
  fun i j => digits (C i j)

def mesh (B : Grid d r) (N : ℕ) : Block ℚ d r :=
  Matrix.of fun i j => B i j (4*N)

def integerFrame (B : Grid d r) (N : ℕ) : Block ℤ d r :=
  Matrix.of fun i j => round ((N:ℚ)*mesh B N i j)

end BoundaryDomains.Bounds.FrameCode
