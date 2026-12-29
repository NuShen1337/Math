import Statement.Bounds.Schur.HeightData

/-! # Integer work in one exact complex Schur update -/

namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

/-- Cross products, common denominator and the reduced result of one field operation. -/
structure Trial where
  left : ℤ
  right : ℤ
  den : ℤ
  value : ℚ

def rawMul (x y : ℚ) : Trial :=
  ⟨x.num*y.num,0,(x.den:ℤ)*y.den,x*y⟩

def rawDiv (x y : ℚ) : Trial :=
  ⟨x.num*(y.den:ℤ),0,(x.den:ℤ)*y.num,x/y⟩

def rawAdd (x y : ℚ) : Trial :=
  ⟨x.num*(y.den:ℤ),(x.den:ℤ)*y.num,(x.den:ℤ)*y.den,x+y⟩

def rawSub (x y : ℚ) : Trial :=
  ⟨x.num*(y.den:ℤ),-((x.den:ℤ)*y.num),(x.den:ℤ)*y.den,x-y⟩

/-- Count magnitude bits before reduction, including both summands of the numerator. -/
def Fits (t : Trial) (B : ℕ) : Prop :=
  t.den ≠ 0 ∧ t.value = ((t.left+t.right:ℤ):ℚ)/(t.den:ℚ) ∧
    t.left.natAbs.size ≤ B ∧ t.right.natAbs.size ≤ B ∧
    (t.left+t.right).natAbs.size ≤ B ∧ t.den.natAbs.size ≤ B

/-- Four products, two numerator combinations, two divisions and two final differences. -/
def stageBits (S : ℕ) : List ℕ :=
  [2*S,2*S,2*S,2*S,4*S+1,4*S+1,5*S+1,5*S+1,6*S+2,6*S+2]

def work (M : Data V) (k i j : V) : List Trial :=
  let p := M.1 k k
  if p = 0 then [] else
    let ac := rawMul (M.1 i k) (M.1 k j)
    let bd := rawMul (M.2 i k) (M.2 k j)
    let ad := rawMul (M.1 i k) (M.2 k j)
    let bc := rawMul (M.2 i k) (M.1 k j)
    let u := rawSub ac.value bd.value
    let v := rawAdd ad.value bc.value
    let r := rawDiv u.value p
    let s := rawDiv v.value p
    [ac,bd,ad,bc,u,v,r,s,rawSub (M.1 i j) r.value,rawSub (M.2 i j) s.value]

end BoundaryDomains.Bounds.Schur
