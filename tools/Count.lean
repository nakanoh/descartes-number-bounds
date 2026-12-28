module

import Descartes.Algorithm
meta import Descartes.Algorithm

/-! Diagnostics only. Count the unpartitioned tree and the repeated work of splitting it.
One node means one invocation of check, including immediate exits.
The compiled results of this file are never imported by any proof. -/

open Descartes.Search

structure Counts where
  nodes : Nat := 0
  last : Nat := 0
  powers : Nat := 0
  deriving Repr

instance : Add Counts where
  add a b := ⟨a.nodes + b.nodes, a.last + b.last, a.powers + b.powers⟩

def eachPow (p R : Nat) (f : Nat → Counts) : Nat → Nat → Counts
  | 0, _ => {}
  | n+1, u => if u > R then {} else f u + eachPow p R f n (u*p)

def countLast (L R q : Nat) : Counts :=
  if q < L ∨ R < q ∨ q % 2 = 0 then {}
  else {last := 1} + eachPow q R (fun _ => {powers := 1}) 32 q

def countFactors (R : Nat) (f : Nat → Counts) : Nat → Nat → Nat → Counts
  | 0, _, _ => {}
  | n+1, s, i =>
    if i > R then {}
    else if s < i*i then f s
    else if s % i = 0 then f i + countFactors R f n (s/i) i
    else countFactors R f n s (i+1)

def eachBranch (M S R W : Nat) (f : Nat → Counts) : Nat → Nat → Counts
  | 0, _ => {}
  | n+1, i =>
    if R < i*i then {}
    else if viable M S R W i 24 2 then
      (if sieve i then f i else {}) + eachBranch M S R W f n (i+1)
    else {}

def count (cut : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Counts
  | 0, _, _, _, _, k => {nodes := k}
  | n+1, M, S, b, R, k =>
    let t := S / (2*M-S) + 1
    let L := max b t
    if 2*M ≤ S ∨ R < L then {nodes := k}
    else
      let f := countLast L R
      let k' := if cut ≤ M then 1 else k
      let leaves := f t + f (t+1) + countFactors R f 50000 S 2
      let here : Counts := ⟨k, leaves.last*k', leaves.powers*k'⟩
      here + eachBranch M S R (max 9 t) (fun p =>
        eachPow p (R/p) (fun u => count cut n (M*u^2) (S*geom p u) (p+1) (R/u) k') 32 p)
        50000 L

public def main : IO Unit := do
  for (T,cut,k) in [(1000000,1,1), (10000000,10000,17), (100000000,176400,83), (1000000000,1,1)] do
    let single := count cut 16 1 1 3 T 1
    let split := if k = 1 then single else count cut 16 1 1 3 T k
    IO.println s!"T={T} single={repr single} cut={cut} k={k} split={repr split}"
