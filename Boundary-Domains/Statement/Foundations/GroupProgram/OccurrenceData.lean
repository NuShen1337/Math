import Statement.Foundations.GroupProgram.WordTestData

/-! # The multiplication, word, power and quartic tests with their own occurrences -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

abbrev Test (a b n : ℕ) :=
  (Fin a × Fin 3 × K × K) ⊕ (Fin b × Fin (n+1)) ⊕ Fin 3 ⊕ Unit

def fiveTerms (b n : ℕ) : Expr (Register b n) :=
  .add (power b n 3).term (.add (Atom.neg (power b n 2)).term
    (.add (Atom.neg (power b n 1)).term (.add (Atom.neg (power b n 0)).term Atom.one.term)))

def tests (a b n : ℕ) (w : Text) : Test a b n → Expr (Register b n)
  | .inl (_,i,g,h) => (prodTest b n i g h).term
  | .inr (.inl (i,k)) => (wordTest n w i k).term
  | .inr (.inr (.inl k)) => (powerTest b n k).term
  | .inr (.inr (.inr ())) => fiveTerms b n

def wordBill (w : Text) (X : BoundaryDomains.Table (Register b n) d) (i : Fin b) :=
  ∑ k : Fin (n+1), (eval X (wordTest n w i k).term).rank

def powerBill (X : BoundaryDomains.Table (Register b n) d) :=
  (∑ k : Fin 3, (eval X (powerTest b n k).term).rank) + (eval X (fiveTerms b n)).rank

def tableBill (X : BoundaryDomains.Table (Register b n) d) :=
  ∑ i : Fin 3, ∑ g : K, ∑ h : K, (eval X (prodTest b n i g h).term).rank

def assignment (b n : ℕ) (w : Text) (T U V : Table d) (Z : Sq d) :
    BoundaryDomains.Table (Register b n) d
  | .inl l => (tableAt T U V l.val.1 l.val.2).val
  | .inr (.inl i) => Z^(i.val+1)
  | .inr (.inr (_,k)) => tailValue T U V w (k.val+1)

end BoundaryDomains.RootTable
