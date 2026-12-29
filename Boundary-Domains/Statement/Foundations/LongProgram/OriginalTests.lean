import Statement.Foundations.GroupProgram.GroupLists

/-! # Unshortened multiplication, word and quartic equations -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix Program Short Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

abbrev OriginalVar := Option Label

abbrev OriginalTest (a b : ℕ) := (Fin a × Fin 3 × K × K) ⊕ Fin b ⊕ Unit

def originalPort : Register b n → OriginalVar
  | .inl l => some l
  | .inr _ => none

def originalChoice (b n : ℕ) : OriginalVar → Register b n
  | none => .inr (.inl 0)
  | some l => .inl l

def originalWord (b n : ℕ) (w : Text) : Expr OriginalVar :=
  w.foldr (fun s u => .mul ((nameRoot b n s).rename originalPort).term u) (.const 1)

def originalDiff (x y : Expr OriginalVar) : Expr OriginalVar :=
  .add x (.mul (.const (-1)) y)

def originalQuartic : Expr OriginalVar :=
  let z := Expr.var (none : OriginalVar)
  let zz := Expr.mul z z
  .add (originalDiff (originalDiff (originalDiff (.mul zz zz) (.mul zz z)) zz) z) (.const 1)

def originalTests (a b : ℕ) : OriginalTest a b → Expr OriginalVar
  | .inl (_,i,g,h) => ((prodTest b 718 i g h).rename originalPort).term
  | .inr (.inl _) => originalDiff (.var none) (originalWord b 718 (mainWord Order))
  | .inr (.inr _) => originalQuartic

end BoundaryDomains.RootTable
