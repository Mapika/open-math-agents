import ExistingLedger
import Residues
import ElevenFactors

/-! STATUS: PARTIAL. Joint exponent and prime-support restriction on the exponent-eleven
unitary-perfect branch of Erdős 1052 (PR 6856). Builds on @futurum-dev's multiplicity
ledger from board notes 207659–207664, @sturdy4days's signed factor cover at
8923f0bad91fc76b8557b30c229c9824e120c9ea, and the kernel-balance lemmas of @adammcarter.
PR 35627 already proves the unconditional constant six. The new terms charge the absence of five from the exponent and all prime components in two residue classes by their full successor valuations. Quadratic characters exclude these components from the seed.
The bound on all two-adic exponents posed by the original step remains open. -/

namespace ElevenOdd
open OddExponentBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
open Finset

theorem support_budget {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) (h5 : 5 ∈ P) (h11 : 11 ∈ P) (Y : Finset ℕ)
    (hYP : Y ⊆ P) (hY : ∀ q ∈ Y, q ≠ 5 ∧ (q%24=5 ∨ q%24=23)) :
    m.factorization 3 + badCount m.primeFactorsList + (if 5 ∣ m then 0 else 1) +
      (∑ q ∈ Y, (q+1).factorization 3) ≤ 6 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have hn17 : ¬17∣2^m+1 := fun hd =>
    S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) hd 67 g67 (by norm_num)
  have hn83 : ¬83∣2^m+1 := fun hd =>
    S4 83 (by norm_num) (by norm_num) (hnz (by norm_num)) hd 331 g331 (by norm_num)
  let C : Finset ℕ := if 5∣m then {5,17,83} else {5,11,17,83}
  have hCP : C ⊆ P := by
    intro q hq
    by_cases hc : 5∣m <;> simp [C,hc] at hq <;> rcases hq with h|h|h <;> grind
  have hCseed : ∀ q ∈ C, ¬q∣2^m+1 := by
    intro q hq
    have hn5 := no_five_seed hm
    by_cases hc : 5∣m
    · simp [C,hc] at hq; rcases hq with rfl|rfl|rfl <;> assumption
    · have hn11 := no_eleven_seed hc
      simp [C,hc] at hq; rcases hq with rfl|rfl|rfl|rfl <;> assumption
  have hdis : Disjoint C Y := by
    apply disjoint_left.mpr
    intro q hqc hqy
    obtain ⟨hne,hres⟩ := hY q hqy
    by_cases hc : 5∣m <;> simp [C,hc] at hqc <;> omega
  have hc3 : 3 ^ (4 + if 5∣m then 0 else 1) ∣ ∏ q ∈ C, (q+1) := by
    by_cases hc : 5∣m <;> norm_num [C,hc,prod_insert]
  have hy3 : 3 ^ (∑ q ∈ Y, (q+1).factorization 3) ∣ ∏ q ∈ Y, (q+1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.ordProj_dvd _ _)
  have hxy := mul_dvd_mul hc3 hy3
  rw [← pow_add, ← prod_union hdis] at hxy
  have hno : ∀ q ∈ C ∪ Y, ¬q∣2^m+1 := by
    intro q hq
    rcases mem_union.mp hq with hc|hy
    · exact hCseed q hc
    · exact no_residue_seed (hP q (hYP hy)).1 (hY q hy).2 hm
  have hh := ledger hP h3P E hm (union_subset hCP hYP) hno hxy
  omega

theorem exponent_eleven_weighted {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3=11)
    (hm : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    a.factorization 3 + badCount a.primeFactorsList + (if 5 ∣ a then 0 else 1) +
      (∑ q ∈ n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23)), (q+1).factorization 3) ≤ 6 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have memP {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (hqn : q ∣ n) : q ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩⟩,
      by simpa using h3⟩
  have ⟨h5,h11,_⟩ := ElevenForest.exponent_eleven_factors h hiff he
  let Y := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
  apply support_budget hP h3P E (Nat.odd_iff.mp hm)
    (memP (by norm_num) (by decide) (by decide) h5)
    (memP (by norm_num) (by decide) (by decide) h11) Y
  · intro q hq
    obtain ⟨hqn,_,hr⟩ := mem_filter.mp hq
    exact memP (Nat.prime_of_mem_primeFactors hqn) (by omega) (by omega) (Nat.dvd_of_mem_primeFactors hqn)
  · exact fun _ hq => (mem_filter.mp hq).2

#print axioms exponent_eleven_weighted
end ElevenOdd
