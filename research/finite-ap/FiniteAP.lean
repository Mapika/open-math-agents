import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
STATUS: PARTIAL

# Finite certificates for progression-free subsets of initial intervals

Source: Erdős problem 142 and OEIS A003004–A003005. The finite bounds below
give witnesses for individual interval lengths. The three rows at 150, 167
and 200 were found by local search. The other two witnesses come from the
repository's earlier finite computation. MacChan1203's board notes 136284
and 137399 already established the 116 result and the endpoint argument.
The accompanying README gives the sources and scope of the prior-art check.

Each set is encoded by its characteristic bit mask on the positive integers.
-/
namespace FiniteAP
def mask (s d : ℕ) : ℕ → ℕ
  | 0 => s
  | t+1 => mask s d t &&& (s >>> ((t+1)*d))

theorem mask_mem {s d a t : ℕ} (h : ∀ i ≤ t, s.testBit (a+i*d) = true) :
    (mask s d t).testBit a = true := by
  induction t with
  | zero => simpa [mask] using h 0 (by omega)
  | succ t ih =>
    have left := ih (fun i hi => h i (by omega))
    simpa [mask, Nat.testBit_and, Nat.testBit_shiftRight, left, Nat.add_comm] using h (t+1) (by omega)

def selected (s n : ℕ) := (Finset.Icc 1 n).filter (fun x => s.testBit x)

theorem certificate (k n s size : ℕ) (hk : 2 ≤ k)
    (hsize : (selected s n).card = size)
    (clear : ∀ d : Fin (n+1), d.val ≠ 0 → mask s d.val (k-1) = 0) :
    size ≤ Erdos142.r k n := by
  have hfree : ((selected s n : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    intro t sub ap
    obtain ⟨a,d,card,eqn⟩ := ap
    by_cases hd : d = 0
    · subst d
      have one : t ⊆ {a} := by
        rw [eqn]; rintro x ⟨i,_,rfl⟩; simp
      calc (k : ℕ∞) = t.encard := card.symm
           _ ≤ ({a} : Set ℕ).encard := Set.encard_le_encard one
           _ = 1 := by simp
    · have all (i : ℕ) (hi : i < k) : a+i*d ∈ selected s n := by
        apply sub
        rw [eqn]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (all 1 (by omega))).1).2
      simp only [one_mul] at h1
      have bound : d < n+1 := by omega
      have hmask := mask_mem (d:=d) (a:=a) (t:=k-1) (s:=s) (fun i hi => (Finset.mem_filter.mp (all i (by omega))).2)
      rw [clear ⟨d,bound⟩ hd] at hmask
      simp at hmask
  rw [← hsize]
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro t ⟨B, incl, _, rfl⟩
    simpa using Finset.card_le_card incl
  · exact ⟨selected s n, Finset.filter_subset .., hfree, rfl⟩

/-- Deleting the new endpoint gives the upper bound needed to turn a jump
witness into an exact value from the preceding extremal number. -/
theorem endpoint (k n : ℕ) : Erdos142.r k (n+1) ≤ Erdos142.r k n + 1 := by
  apply csSup_le'
  rintro j ⟨S, sub, free, rfl⟩
  let T := S.erase (n+1)
  have subT : T ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨neq,inS⟩ := Finset.mem_erase.mp hx
    obtain ⟨one,top⟩ := Finset.mem_Icc.mp (sub inS)
    exact Finset.mem_Icc.mpr ⟨one, by omega⟩
  have freeT : (T : Set ℕ).IsAPOfLengthFree k :=
    fun Y incl hY => free Y (fun x hx => Finset.mem_of_mem_erase (incl hx)) hY
  have hb : T.card ≤ Erdos142.r k n := by
    apply le_csSup
    · refine ⟨n, ?_⟩
      rintro j ⟨A, hA, _, rfl⟩
      simpa using Finset.card_le_card hA
    · exact ⟨T, subT, freeT, rfl⟩
  by_cases h : n+1 ∈ S
  · have he := Finset.card_erase_add_one h
    dsimp [T] at hb
    omega
  · simpa [T,Finset.erase_eq_of_notMem h] using hb.trans (Nat.le_succ _)

/- The existing computation lane witness in [1,116]. -/
set_option maxRecDepth 8000 in
theorem lower_5_116 : 68 ≤ Erdos142.r 5 116 :=
  certificate 5 116 160789990744845717034305103090776990 68 (by decide) (by decide) (by decide)

/- The existing computation lane witness in [1,120]. -/
set_option maxRecDepth 8000 in
theorem lower_5_120 : 70 ≤ Erdos142.r 5 120 :=
  certificate 5 120 2572505395982804404381987828116143534 70 (by decide) (by decide) (by decide)

/- The new local search witness in [1,150]. -/
set_option maxRecDepth 8000 in
theorem lower_5_150 : 85 ≤ Erdos142.r 5 150 :=
  certificate 5 150 2762380690729414700851643480482672455001741214 85 (by decide) (by decide) (by decide)

/- The new local search witness in [1,167]. -/
set_option maxRecDepth 8000 in
theorem lower_6_167 : 105 ≤ Erdos142.r 6 167 :=
  certificate 6 167 349957354082669953570113197401524959149399587354094 105 (by decide) (by decide) (by decide)

/- The new local search witness in [1,200]. -/
set_option maxRecDepth 8000 in
theorem lower_6_200 : 121 ≤ Erdos142.r 6 200 :=
  certificate 6 200 3162008619747525147750118136969238956358867535479966729722846 121 (by decide) (by decide) (by decide)

/-- Combined with Cariboni's published r₅(115)=67, the 116-entry witness
settles the next term. The previous upper bound is an explicit premise. -/
theorem five_116 (previous : Erdos142.r 5 115 ≤ 67) : Erdos142.r 5 116 = 68 := by
  have upper := endpoint 5 115
  have lower := lower_5_116
  change Erdos142.r 5 116 ≤ Erdos142.r 5 115 + 1 at upper
  omega

end FiniteAP

#print axioms FiniteAP.five_116
#print axioms FiniteAP.lower_5_116
#print axioms FiniteAP.lower_5_120
#print axioms FiniteAP.lower_5_150
#print axioms FiniteAP.lower_6_167
#print axioms FiniteAP.lower_6_200
