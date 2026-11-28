import Mathlib

/-!
STATUS: KNOWN

Gyan Ranjan Rout, MathOverflow 501760, 2025, https://mathoverflow.net/questions/501760.
The source asks about pooled prefix and suffix sums for two positive integer
sequences whose ordered interiors are fixed and whose four endpoints have fixed
multiplicities. DSM already provided a length-four counterexample in the source
comments. Rout then asked about positive odd lengths, specifically five.

This file extends DSM's first example to every length at least four using
repeated interior ones. Sliding an interval of consecutive prefix sums by one
gives identical pooled multiplicities. A count at 2 distinguishes the individual
spectra. The main theorem uses additive pooling, as in DSM's accepted example.
The last check at length five also works under maximum-multiplicity pooling.
The written construction and prior-art check appear in TARGETS.md.
-/

namespace PrefixSuffixPairs
open List

def prefixSums (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (s+x) :: prefixSums (s+x) xs

def spectrum (xs : List ℕ) : Multiset ℕ :=
  (prefixSums 0 xs : Multiset ℕ) + (prefixSums 0 xs.reverse : Multiset ℕ)

def ends (xs : List ℕ) : Multiset ℕ := ↑[xs.head!, xs.reverse.head!]
def interior (xs : List ℕ) := xs.tail.dropLast

private def word (x n y z : ℕ) := x :: (replicate n 1 ++ [y,z])

private theorem prefix_ones (s n : ℕ) (xs : List ℕ) :
    prefixSums s (replicate n 1 ++ xs) =
      range' (s+1) n ++ prefixSums (s+n) xs := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ, cons_append, prefixSums, ih, range'_succ]
    simp [Nat.add_assoc, Nat.add_comm n 1]

private def run (x n : ℕ) : Multiset ℕ := ↑(range' x n)

private theorem spectrum_word (x n y z : ℕ) :
    spectrum (word x n y z) =
      run x (n+1) + {x+n+y} + {x+n+y+z} + {x+n+y+z} + {z} + run (z+y) (n+1) := by
  simp [spectrum, word, prefixSums, prefix_ones, run, List.range'_succ,
    ← Multiset.coe_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    ← Multiset.cons_coe, ← Multiset.singleton_add]
  abel

private theorem slide (x n : ℕ) :
    run x n + {x+n} = {x} + run (x+1) n := by
  have h : range' x n ++ [x+n] = x :: range' (x+1) n :=
    List.range'_1_concat.symm.trans List.range'_succ
  simpa [run, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, add_comm] using
    congrArg (fun l : List ℕ => (l : Multiset ℕ)) h

private theorem pool (n : ℕ) :
    spectrum (word 1 n 2 3) + spectrum (word 2 n 3 1) =
      spectrum (word 3 n 2 1) + spectrum (word 1 n 3 2) := by
  ext j
  have h := congrArg (Multiset.count j) (slide 2 (n+1))
  have g := congrArg (Multiset.count j) (slide 3 (n+1))
  simp only [spectrum_word, Multiset.count_add] at *
  simp only [Nat.reduceAdd] at *
  rw [show 2+(n+1)=1+n+2 by omega] at h
  rw [show 3+(n+1)=1+n+3 by omega] at g
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.reduceAdd] at *
  omega

private theorem count_run (j x n : ℕ) :
    (run x n).count j = if x ≤ j ∧ j < x+n then 1 else 0 := by
  rw [run, Multiset.coe_count, List.Nodup.count (List.nodup_range' 1)]
  simp only [List.mem_range', one_mul]
  congr 1
  apply propext
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · rintro ⟨hx,hn⟩
    exact ⟨j-x,by omega,by omega⟩

private theorem ordered_pair_ne (n : ℕ) (hn : 0 < n) :
    ({spectrum (word 1 n 2 3), spectrum (word 2 n 3 1)} : Multiset _) ≠
    {spectrum (word 3 n 2 1), spectrum (word 1 n 3 2)} := by
  intro h
  have hmem : spectrum (word 3 n 2 1) ∈
      ({spectrum (word 1 n 2 3), spectrum (word 2 n 3 1)} : Multiset _) := by simp [h]
  have hmem := Multiset.mem_cons.mp hmem
  simp only [Multiset.mem_singleton] at hmem
  rcases hmem with h | h <;> apply_fun Multiset.count 2 at h <;>
    simp [spectrum_word, count_run] at h
  omega

/-- The source hypotheses and the failure of the unordered multiset conclusion. -/
def Counterexample (k : ℕ) (A A' B B' : List ℕ) : Prop :=
  (∀ xs ∈ [A,A',B,B'], xs.length = k ∧ ∀ i ∈ xs, 0 < i) ∧
  interior A = interior B ∧ interior A' = interior B' ∧
  ends A + ends A' = ends B + ends B' ∧
  spectrum A + spectrum A' = spectrum B + spectrum B' ∧
  ({spectrum A, spectrum A'} : Multiset _) ≠ {spectrum B, spectrum B'}

theorem every_length (k : ℕ) (hk : 4 ≤ k) :
    ∃ A A' B B', Counterexample k A A' B B' := by
  let n := k - 3
  refine ⟨word 1 n 2 3, word 2 n 3 1, word 3 n 2 1, word 1 n 3 2, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, pool n, ordered_pair_ne n (by dsimp [n]; omega)⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [word,n,List.mem_replicate] <;> grind
  · simp [word,interior,List.dropLast_append_of_ne_nil]
  · simp [word,interior,List.dropLast_append_of_ne_nil]
  · simp [word,ends]
    decide

theorem length_five_both :
    let A := [2,10,100,3,6]
    let A' := [3,2,100,6,10]
    let B := [6,10,100,3,2]
    let B' := [10,2,100,6,3]
    Counterexample 5 A A' B B' ∧ spectrum A ⊔ spectrum A' = spectrum B ⊔ spectrum B' := by
  dsimp only
  constructor
  · refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp
  · decide

#print axioms every_length
#print axioms length_five_both
end PrefixSuffixPairs
