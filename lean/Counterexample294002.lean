/-!
# A counterexample to the every-n form of the Khan–Shparlinski–Yankov congruence

P(n) = {(x, y) : 1 ≤ x, y ≤ n − 1, x·y ≡ 1 (mod n)}, v(n) = number of corners of its convex hull.
The 2008 conjecture says v(n) ≡ 2(τ(n−1) − 1) (mod 4) for almost all n.
At n = 294002 we have n − 1 = 294001 prime, so τ(n−1) = 2 and 2(τ(n−1) − 1) = 2,
while the hull has 20 corners, and 20 − 2 = 18 is not a multiple of 4.

This file checks a finite certificate by evaluation (`native_decide`, so the compiler is trusted):
* every listed corner is in P(n), and the corners are listed counter-clockwise;
* every point of P(n) lies on the inner side (or on the line) of each of the 20 edges;
* each listed corner is a strict turn (so it is a genuine corner, not a point on an edge);
* 294001 is prime.
Together these say that the convex hull of P(n) is exactly the 20-gon below.
Core Lean 4.19 only (no Mathlib), so the step "certificate ⇒ the hull has exactly these corners"
is the standard fact about convex polygons, stated in proof.md, not formalised here.
-/

def N : Nat := 294002
def NI : Int := 294002

/-- modular inverse by the extended Euclidean algorithm, with fuel; returns 0 if none -/
def invMod (a m : Nat) : Nat :=
  let rec go (fuel : Nat) (r0 r1 : Int) (t0 t1 : Int) : Int × Int :=
    match fuel with
    | 0 => (r0, t0)
    | fuel + 1 =>
      if r1 = 0 then (r0, t0)
      else go fuel r1 (r0 - (r0 / r1) * r1) t1 (t0 - (r0 / r1) * t1)
  let (g, t) := go 100 (m : Int) ((a % m : Nat) : Int) 0 1
  if g = 1 then (t % (m : Int)).toNat else 0

/-- all points of P(N), x increasing -/
def pts : Array (Int × Int) := Id.run do
  let mut out : Array (Int × Int) := #[]
  for x in [1:N] do
    if Nat.gcd x N = 1 then
      out := out.push ((x : Int), ((invMod x N : Nat) : Int))
  return out

/-- the 20 corners, counter-clockwise -/
def corners : List (Int × Int) :=
  [(1, 1), (98001, 3), (248771, 13), (278925, 39), (290095, 301), (292047, 1955),
   (293701, 3907), (293963, 15077), (293989, 45231), (293999, 196001), (294001, 294001),
   (196001, 293999), (45231, 293989), (15077, 293963), (3907, 293701), (1955, 292047),
   (301, 290095), (39, 278925), (13, 248771), (3, 98001)]

def cross (o a b : Int × Int) : Int :=
  (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1)

def inP (p : Int × Int) : Bool :=
  1 ≤ p.1 && p.1 < NI && 1 ≤ p.2 && p.2 < NI && (p.1 * p.2) % NI = 1

def edges : List ((Int × Int) × (Int × Int)) :=
  corners.zip (corners.drop 1 ++ corners.take 1)

def triples : List ((Int × Int) × (Int × Int) × (Int × Int)) :=
  (corners.getLast! :: corners.dropLast).zip (corners.zip (corners.drop 1 ++ corners.take 1))

/-- trial division by every d with 2 ≤ d and d * d ≤ p -/
def isPrimeNat (p : Nat) : Bool :=
  p ≥ 2 && (List.range (p + 1)).all fun d => d < 2 || d * d > p || p % d ≠ 0

/-- the points really are P(N): each listed y is the inverse of x -/
def ptsCorrect : Bool := pts.all inP

def cornersOK : Bool := corners.all inP && corners.length = 20

def allInside : Bool :=
  edges.all fun (e : (Int × Int) × (Int × Int)) => pts.all fun p => cross e.1 e.2 p ≥ 0

def strictCorners : Bool :=
  triples.all fun (t : (Int × Int) × (Int × Int) × (Int × Int)) => cross t.1 t.2.1 t.2.2 > 0

/-- exactly two corners lie on x + y = N -/
def onAntidiagonal : Nat := (corners.filter fun p => p.1 + p.2 = NI).length

theorem certificate :
    ptsCorrect = true ∧ pts.size = 137088 ∧ cornersOK = true ∧ allInside = true ∧
    strictCorners = true ∧ onAntidiagonal = 2 ∧ isPrimeNat 294001 = true := by
  native_decide

/-- the smallest value of x + (N − y) over P(N) is 3910, reached only at (1955, 292047) -/
theorem unique_minimum :
    (pts.all fun p => p.1 + (NI - p.2) ≥ 3910) = true ∧
    (pts.filter fun p => p.1 + (NI - p.2) = 3910).toList = [((1955 : Int), (292047 : Int))] := by
  native_decide

theorem diagonal_point : 1955 * 1955 + 1 = 13 * 294002 := by decide

#print axioms certificate
#print axioms unique_minimum
#print axioms diagonal_point
