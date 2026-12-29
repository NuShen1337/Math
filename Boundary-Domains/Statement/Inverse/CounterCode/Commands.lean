import Statement.Inverse.Printer.PrintCode

/-! # Finite programs with unary registers and an output tape -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

abbrev File := ℕ → ℕ

def write (s : File) (i v : ℕ) : File := fun j => if j=i then v else s j

inductive Cmd
  | act (i : ℕ) (m : Motion) (a : Action)
  | seq (p q : Cmd)
  | loop (i : ℕ) (p : Cmd)

def letters (a : Action) : List Action := if a=.pause then [] else [a]

def modifyAt (s : File) (i : ℕ) (m : Motion) := write s i (m.perform (s i))

/-- The last two arguments are elapsed steps and the output with pauses removed.
A loop test, including its final negative test, costs one step. -/
inductive Exec : Cmd → File → File → ℕ → List Action → Prop
  | atom (s i m a) : Exec (.act i m a) s (modifyAt s i m) 1 (letters a)
  | seq {p q s t u i j v w} : Exec p s t i v → Exec q t u j w →
      Exec (.seq p q) s u (i+j) (v++w)
  | done {s : File} {i p} : s i=0 → Exec (.loop i p) s s 1 []
  | more {s t u : File} {i p n m v w} : s i≠0 → Exec p s t n v →
      Exec (.loop i p) t u m w → Exec (.loop i p) s u (1+(n+m)) (v++w)

def Does (p : Cmd) (s t : File) : Prop := ∃ n, Exec p s t n []

def Keeps (r : ℕ) (s t : File) : Prop := ∀ i < r, t i=s i

def bump (i : ℕ) := Cmd.act i .inc .pause
def lower (i : ℕ) := Cmd.act i .dec .pause
def clear (i : ℕ) := Cmd.loop i (lower i)

def pour (i j : ℕ) := Cmd.loop i (.seq (lower i) (bump j))

def scatter (i j k : ℕ) := Cmd.loop i (.seq (lower i) (.seq (bump j) (bump k)))

def duplicate (i j k : ℕ) := Cmd.seq (clear j) (.seq (clear k) (.seq (scatter i j k) (pour k i)))

def returnTo (i r : ℕ) := Cmd.seq (clear r) (pour i r)

end BoundaryDomains.Counter
