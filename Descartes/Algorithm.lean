module

@[expose] public section

/-!
A conservative, integer-only verifier. Fuel exhaustion returns false. Each loop is
structural. Composite guesses may be checked as well as primes.
-/

namespace Descartes.Search

def geom (p u : Nat) := (p*u^2-1)/(p-1)

def accept (m s : Nat) : Bool :=
  let d := 2*m-s
  d == 0 || s % d != 0 || s / d < 9 || (m == 9018009 && s / d == 22021)

def powers (p R : Nat) (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, u => if u > R then true else f u && powers p R f n (u*p)

def lastTest (M S L R q : Nat) : Bool :=
  if q < L ∨ R < q ∨ q % 2 = 0 then true
  else powers q R (fun u => accept (M*u^2) (S*geom q u)) 32 q

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

def lower (s : Nat) : List Nat → Nat
  | [] => 2
  | n :: ns => if Nat.gcd s (factorial n) = 1 then max (n+1) (lower s ns) else 2

def advance (s i : Nat) := max (i+1) (lower s [8, 16, 32, 64, 128, 256, 512, 1024])

def factors (R : Nat) (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, s, i =>
    if i > R then true
    else if s < i*i then f s
    else if s % i = 0 then f i && factors R f n (s/i) i
    else factors R f n s (advance s i)

def viable (M S R W i : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, k =>
    if R < i^(k+1) then decide (i*(2*M-S) ≤ 2*k*M + i*S/W)
    else viable M S R W i n (k+1)

def sieve (i : Nat) : Bool :=
  i % 2 != 0 && (i == 3 || i % 3 != 0) && (i == 5 || i % 5 != 0)

def branches (M S R W : Nat) (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, i =>
    if R < i*i then true
    else if viable M S R W i 24 2 then
      (!sieve i || f i) && branches M S R W f n (i+1)
    else true

/-- Assign an entire subtree to one residue class on first crossing the split point. -/
def check (cut : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, M, S, b, R, k, j =>
    let t := S / (2*M-S) + 1
    let L := max b t
    if (cut ≤ M ∧ (M+S) % k ≠ j) ∨ 2*M ≤ S ∨ R < L then true
    else
      let test := lastTest M S L R
      test t && test (t+1) && factors R test 50000 S 2 &&
      branches M S R (max 9 t) (fun p =>
        powers p (R/p) (fun u => check cut n (M*u^2) (S*geom p u) (p+1) (R/u)
          (if cut ≤ M then 1 else k) (if cut ≤ M then 0 else j)) 32 p)
        50000 L

def verify (T cut k j : Nat) : Bool := check cut 16 1 1 3 T k j

end Descartes.Search
