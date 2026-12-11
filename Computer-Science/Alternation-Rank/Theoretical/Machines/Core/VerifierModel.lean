import Statement

namespace NPOracle

namespace CertificateVerifier

structure Signs (n : Nat) where
  positive : (i : Fin n) → Fin i.val → Bool
  negative : (i : Fin n) → Fin i.val → Bool

variable {n : Nat}

def Signs.graph (G : Signs n) : SignedDAG n where
  pos i j := G.positive i j = true
  neg i j := G.negative i j = true

def implies (a b : Bool) : Bool := !a || b

def localTest (G : Signs n) (i : Fin n) (p q : History i) : Bool :=
  (List.finRange i.val).all fun j =>
    implies (G.positive i j) (implies (p j) (q j)) &&
    implies (G.negative i j) (implies (q j) (p j))

def pairTest (G : Signs n) (x y : Transcript n) : Bool :=
  (List.finRange n).all fun i =>
    implies (x i) (implies (localTest G i (history x i) (history y i)) (y i))

/-- A certificate has a zero start, an alternating output, legal words,
and compatibility for every chronological pair. -/
def check {k : Nat} (G : Signs n) (out : Transcript n → Bool) (legal : Transcript n → Bool)
    (v : Fin (k + 1) → Transcript n) : Bool :=
  (List.finRange n).all (fun i => !(v 0 i)) &&
  (List.finRange k).all (fun i => Bool.xor (out (v i.castSucc)) (out (v i.succ))) &&
  (List.finRange (k + 1)).all (fun i =>
    legal (v i) && (List.finRange (k + 1)).all (fun j =>
      implies (decide (i < j)) (pairTest G (v i) (v j))))

end CertificateVerifier

end NPOracle
