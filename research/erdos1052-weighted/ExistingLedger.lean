import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

/-! A simultaneous budget for the multiplicities of prime factors of an odd two-exponent. -/
namespace OddExponentBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

theorem quotient_residue {x k : ℕ} (ho : Odd k) (hx : 3∣x+1) :
    (x^k+1)/(x+1) ≡ k [MOD 3] := by
  let z := (x^k+1)/(x+1)
  have hdiv : x+1 ∣ x^k+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  have he : (x+1)*z = x^k+1 := Nat.mul_div_cancel' hdiv
  have hgeom := geom_sum_mul (-(x:ℤ)) k
  rw [ho.neg_pow] at hgeom
  have he' : ((x:ℤ)+1)*(z:ℤ) = (x:ℤ)^k+1 := by exact_mod_cast he
  have heq : ((∑ i ∈ Finset.range k, (-(x:ℤ))^i) - (z:ℤ))*((x:ℤ)+1) = 0 := by
    linear_combination -hgeom - he'
  have hsum := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (by positivity))
  have hsum' := congrArg (Int.castRingHom (ZMod 3)) hsum
  simp only [map_sum,map_pow,map_neg,Int.coe_castRingHom,Int.cast_natCast] at hsum'
  have hx' := (ZMod.natCast_eq_zero_iff _ _).mpr hx
  push_cast at hx'
  have hy : -(x : ZMod 3)=1 := by linear_combination -hx'
  change z ≡ k [MOD 3]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [hy] using hsum'.symm

def badCount (L : List ℕ) := (L.filter (fun p => p%3=2)).length

theorem witnesses (L : List ℕ) (ho : Odd L.prod)
    (hsq : ∀ p, p.Prime → p%3=2 → ¬p*p ∣ 2^L.prod+1) :
    ∃ T : Finset ℕ, T.card=badCount L ∧ ∀ p∈T, p.Prime ∧ p%3=2 ∧ p ∣ 2^L.prod+1 := by
  classical
  induction L with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons k L ih =>
    rw [List.prod_cons] at *
    obtain ⟨hk,hL⟩ := Nat.odd_mul.mp ho
    let x := 2^L.prod
    have he : 2^(k*L.prod) = x^k := by rw [Nat.mul_comm,pow_mul]
    have hd : x+1 ∣ x^k+1 := by simpa using hk.nat_add_dvd_pow_add_pow x 1
    obtain ⟨T,hcard,hT⟩ := ih hL (fun p hp hmod hd' => hsq p hp hmod (he ▸ hd'.trans hd))
    have hTall : ∀ p∈T, p.Prime ∧ p%3=2 ∧ p ∣ 2^(k*L.prod)+1 := by
      intro p hp
      exact ⟨(hT p hp).1,(hT p hp).2.1,he ▸ (hT p hp).2.2.trans hd⟩
    by_cases hbad : k%3=2
    · have hmod := quotient_residue hk (three_dvd_two_pow_add_one (Nat.odd_iff.mp hL))
      change ((x^k+1)/(x+1))%3 = k%3 at hmod
      obtain ⟨p,hp,hpd,hp3⟩ := exists_prime_mod3 _ (hmod.trans hbad)
      have hsplit := Nat.mul_div_cancel' hd
      have hnew : p∉T := by
        intro hpm
        apply hsq p hp hp3
        rw [he,← hsplit]
        exact mul_dvd_mul (hT p hpm).2.2 hpd
      refine ⟨insert p T,by simp [badCount,hbad,hnew,hcard,badCount] at *,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ⟨hp,hp3,he ▸ hpd.trans (Nat.div_dvd_of_dvd hd)⟩
      · exact hTall q hq
    · exact ⟨T,by simpa [badCount,hbad] using hcard,hTall⟩

end OddExponentBudget

namespace OddExponentBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
theorem odd_seed_lift {a p z : ℕ} (hp : p.Prime) (hpo : Odd p) (hs : p ∣ z^a+1) :
    a.factorization p + 1 ≤ (z^a+1).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  let e := a.factorization p
  let b := ordCompl[p] a
  let x := z^b
  have hba : b*p^e = a := by rw [Nat.mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self a p
  have hs' : p ∣ x^(p^e)+1 := by simpa only [x,← pow_mul,hba] using hs
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hs'
  push_cast at hcast
  rw [ZMod.pow_card_pow] at hcast
  have hbase : p ∣ x+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hcast)
  have hn : ¬p ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hbase)
  have hval := padicValNat.pow_add_pow hpo hbase hn (show Odd (p^e) from hpo.pow)
  simp only [one_pow] at hval
  rw [← Nat.factorization_def _ hp,← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp,hp.factorization_pow,Finsupp.single_eq_same] at hval
  have hlow := hp.factorization_pos_of_dvd (by positivity : x+1≠0) hbase
  have hpow : x^(p^e) = z^a := by rw [← hba,pow_mul]
  rw [hpow] at hval
  change e+1 ≤ _
  omega

end OddExponentBudget

namespace OddExponentBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
theorem ledger {m e j : ℕ} {P X : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hm : m % 2 = 1) (hXP : X ⊆ P) (havoid : ∀ p∈X, ¬p∣2^m+1)
    (hx : 3^j ∣ ∏ p∈X,(p+1)) :
    m.factorization 3 + badCount m.primeFactorsList + j + 1 ≤ e := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hm0 : m≠0 := by omega
  have hprod := Nat.prod_primeFactorsList hm0
  have seedOdd : Odd (2^m+1) := ((even_two : Even (2:ℕ)).pow_of_ne_zero hm0).add_one
  have hsq : ∀ p, p.Prime → p%3=2 → ¬p*p ∣ 2^m+1 := by
    intro p hp hp3 hd
    have hpd := (dvd_mul_right p p).trans hd
    have hp2 := seedOdd.ne_two_of_dvd_nat hpd
    exact S_sq hP hK E hp hp2 (hnz (by omega)) ((hd.mul_right _).mul_right _)
  obtain ⟨T,hcard,hT⟩ := witnesses m.primeFactorsList
    (by rw [hprod]; exact Nat.odd_iff.mpr hm) (by rw [hprod]; exact hsq)
  rw [hprod] at hT
  have hTP : T ⊆ P := by
    intro p hp
    have H := hT p hp
    exact S2 p H.1 (seedOdd.ne_two_of_dvd_nat H.2.2) (hnz (by have := H.2.1; omega)) H.2.2
  have hdis : Disjoint T X := by
    rw [Finset.disjoint_left]
    exact fun p hp hX => havoid p hX (hT p hp).2.2
  have ht : 3^T.card ∣ ∏ p∈T,(p+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by have := (hT p hp).2.1; omega)
  have hs := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : 2^m+1≠0)).mpr
    (odd_seed_lift Nat.prime_three (by decide) (three_dvd_two_pow_add_one hm))
  have hf := mul_dvd_mul hs (mul_dvd_mul ht hx)
  rw [← Finset.prod_union hdis,← pow_add,← pow_add] at hf
  by_contra! hh
  exact budget_kernel3 hP h3P E (Finset.union_subset hTP hXP)
    ((pow_dvd_pow 3 (by omega)).trans hf)

end OddExponentBudget

namespace OddExponentBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
theorem joint_budget {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) : m.factorization 3 + badCount m.primeFactorsList ≤ 7 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  let X : Finset ℕ := {17,83}
  have hXP : X ⊆ P := by
    intro p hp
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact g17
    · exact g83
  have havoid : ∀ p∈X, ¬p∣2^m+1 := by
    intro p hX hd
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hX
    rcases hX with rfl|rfl
    · exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) hd 67 g67 (by norm_num)
    · exact S4 83 (by norm_num) (by norm_num) (hnz (by norm_num)) hd 331 g331 (by norm_num)
  have hx : 3^3 ∣ ∏ p∈X,(p+1) := by norm_num [X,Finset.prod_insert]
  have hh := ledger hP h3P E hm hXP havoid hx
  omega

theorem exponent_eleven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3=11)
    (hm : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    a.factorization 3 + badCount a.primeFactorsList ≤ 7 := by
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
  exact joint_budget hP h3P E (Nat.odd_iff.mp hm)

end OddExponentBudget
