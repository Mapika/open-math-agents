import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1

/-! The squarefree cyclotomic charge and the repeated geometric-quotient charge
can be added. The former is applied at the radical of the exponent, after which
each further prime factor in the classes 0 and 2 modulo 3 pays for a new
occurrence in the prime factorization of the seed. The proof of the geometric
quotient congruence is due to Théo Studer (PR 35627). -/
namespace Erdos1052.OddExponentMultiplicity

open Finset
open scoped BigOperators

/-- Marked odd prime factors of the seed or the core, counted with multiplicity. -/
def mark (p : ℕ) : Bool := decide (p ≠ 2 ∧ (p%3 ≠ 1 ∨ p%8 = 3))

def w (n : ℕ) : ℕ := (n.primeFactorsList.filter mark).length

private theorem wmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y) = w x + w y := by
  simpa [w,List.filter_append] using ((Nat.perm_primeFactorsList_mul hx hy).filter mark).length_eq
private theorem wprod {ι : Type} (F : Finset ι) (f : ι → ℕ) (h : ∀ x ∈ F, f x ≠ 0) :
    w (∏ x ∈ F, f x) = ∑ x ∈ F, w (f x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [w]
  | @insert x F hx ih =>
    have hF : ∀ y ∈ F, f y ≠ 0 := fun y hy => h y (by simp [hy])
    rw [Finset.prod_insert hx,Finset.sum_insert hx,wmul (h x (by simp)) (Finset.prod_ne_zero_iff.mpr hF),ih hF]
private theorem wdiv {x y : ℕ} (h : x ∣ y) (hy : y ≠ 0) : w x ≤ w y := by
  obtain ⟨z,rfl⟩ := h
  rw [wmul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega
private theorem wprime {p : ℕ} (hp : p.Prime) : w p = if mark p then 1 else 0 := by
  simp [w,Nat.primeFactorsList_prime hp]
  split <;> simp_all
private theorem wtwo : w 2 = 0 := by rw [wprime Nat.prime_two]; decide
private theorem wthree : w 3 = 1 := by rw [wprime Nat.prime_three]; decide
private theorem wpow (t : ℕ) : w (2^t) = 0 := by
  induction t with
  | zero => simp [w]
  | succ t ih => rw [pow_succ,wmul (by positivity) (by decide),ih,wtwo,zero_add]
private theorem odd_mark {m : ℕ} (ho : Odd m) (hmod : m%3 ≠ 1) : 0 < w m := by
  by_contra! empty
  have e : m.primeFactorsList.filter mark = [] := List.length_eq_zero_iff.mp (by simpa [w] using empty)
  have all : ∀ p ∈ m.primeFactorsList, p%3=1 := by
    intro p hp
    by_contra bad
    have pne : p ≠ 2 := by
      rintro rfl
      have h := Nat.dvd_of_mem_primeFactorsList hp
      obtain ⟨j,hj⟩ := ho
      omega
    have hin : p ∈ m.primeFactorsList.filter mark := List.mem_filter.mpr ⟨hp,by simp [mark,pne,bad]⟩
    simp [e] at hin
  have res (L : List ℕ) (hL : ∀ p ∈ L, p%3=1) : L.prod%3=1 := by
    induction L with
    | nil => decide
    | cons p L ih =>
      rw [List.prod_cons,Nat.mul_mod,hL p (by simp),ih (fun q hq => hL q (by simp [hq]))]
  have h := res _ all
  rw [Nat.prod_primeFactorsList ho.pos.ne'] at h
  omega

private lemma odd_power_mod_three (x k : ℕ) (hx : x%3=2) : x^(2*k+1)%3=2 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add, Nat.mul_mod, ih]
    have h2 : x^2%3=1 := by rw [Nat.pow_mod,hx]
    rw [h2]

/-- For odd r and x ≡ −1 modulo three, the odd geometric quotient
(x^r + 1)/(x+1) is congruent to r modulo three. -/
private theorem odd_quotient (x r : ℕ) (hx : x%3=2) (hr : r%2=1) :
    ∃ c, x^r+1=(x+1)*c ∧ c%3=r%3 := by
  obtain ⟨k,rfl⟩ : ∃ k, r=2*k+1 := ⟨r/2,by omega⟩
  induction k with
  | zero => exact ⟨1,by simp,by decide⟩
  | succ k ih =>
    obtain ⟨c,hc,hm⟩ := ih (by omega)
    refine ⟨c+x^(2*k+1)*(x-1),?_,?_⟩
    · have hsub : x-1+1=x := by omega
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,mul_add,←hc]
      nlinarith [congrArg (fun v => x^(2*k+1)*x*v) hsub,
        congrArg (fun v => x^(2*k+1)*v) hsub]
    · rw [Nat.add_mod, Nat.mul_mod,odd_power_mod_three x k hx,hm]
      have hx' : (x-1)%3=1 := by omega
      rw [hx']
      omega

/-- The balance bounds the complete marked weight of the seed. -/
theorem seed_cap {a c u : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (seed : 2^a+1 ∣ u)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p) :
    w (2^a+1) ≤ 1+w c := by
  classical
  have step (p : ℕ) (hp : p.Prime) (hl : 3 ≤ p) :
      w p ≤ (if p=3 then 1 else 0) + w (1+p) := by
    by_cases he : p=3
    · subst p
      simp [wthree]
    rw [if_neg he,zero_add,wprime hp]
    split_ifs with hm
    · have hcut : p ≠ 2 ∧ (p%3 ≠ 1 ∨ p%8=3) := of_decide_eq_true hm
      by_cases hr : p%3=1
      · have h8 := hcut.2.resolve_left (by simpa using hr)
        let z := (1+p)/4
        have eq : 1+p = 4*z := by dsimp [z]; omega
        have odd : Odd z := by apply Nat.odd_iff.mpr; dsimp [z]; omega
        have pos := odd_mark odd (by omega)
        exact pos.trans_le (wdiv (show z ∣ 1+p from ⟨4,by omega⟩) (by omega))
      · have nz : p%3 ≠ 0 := fun hz => he ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)).symm
        have h := wdiv (show 3 ∣ 1+p by omega) (by omega)
        rwa [wthree] at h
    · omega
  have nums (p : ℕ) (hp : p ∈ S) : p ≠ 0 := (hS p hp).1.ne_zero
  have sh (p : ℕ) (_ : p ∈ S) : 1+p ≠ 0 := by omega
  have hu : u ≠ 0 := by
    intro h
    simp [h,Finset.prod_ne_zero_iff.mpr nums, hc.pos.ne'] at balance
  have hc0 := hc.pos.ne'
  have eq := congrArg w balance
  rw [wmul hu (Finset.prod_ne_zero_iff.mpr sh),wprod _ _ sh,
    wmul (by positivity : 2*(2^a*c) ≠ 0) (Finset.prod_ne_zero_iff.mpr nums),wprod _ _ nums,
    wmul (by decide) (by positivity),wtwo,wmul (by positivity) hc.pos.ne',wpow,zero_add,zero_add] at eq
  have order := Finset.sum_le_sum (fun p hp => step p (hS p hp).1 (hS p hp).2)
  rw [Finset.sum_add_distrib] at order
  have once : (∑ p ∈ S, if p=3 then 1 else 0 : ℕ) ≤ 1 := by simp; split <;> omega
  have high := wdiv seed hu
  omega

private theorem pow_two_mod_three {d : ℕ} (hd : Odd d) : 2^d%3=2 := by
  obtain ⟨k,h⟩ := hd
  rw [h]
  exact odd_power_mod_three 2 k (by decide)

/-- An application of the squarefree budget with the auxiliary set {3}
extracts the lower bound on the seed itself, for every odd exponent. -/
theorem squarefree_seed {t : ℕ} (ht : Odd t) : 2^t.primeFactors.card ≤ w (2^t+1) := by
  have hdiv : 3 ∣ 2^t+1 := by have := pow_two_mod_three ht; omega
  obtain ⟨c,hc⟩ := hdiv
  have oddSeed : Odd (2^t+1) := ((by decide : Even (2:ℕ)).pow_of_ne_zero ht.pos.ne').add_one
  have oddC := (Nat.odd_mul.mp (hc ▸ oddSeed)).2
  let u := (2^t+1)*2^(t-1)
  have balance : u * (∏ p ∈ ({3} : Finset ℕ), (1+p)) =
      (2*(2^t*c)) * ∏ p ∈ ({3} : Finset ℕ), p := by
    have e : 2^t = 2^(t-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel ht.pos]
    simp only [u,Finset.prod_singleton]
    rw [hc,e]
    ring
  have lower := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1.squarefree_divisor_budget
    ht oddC (S:={3}) (fun p hp => by simpa using (show p.Prime ∧ 3 ≤ p by
      have : p=3 := Finset.mem_singleton.mp hp
      subst p
      decide)) (dvd_mul_right _ _) balance
  change 2^t.primeFactors.card ≤ 1+w c at lower
  simpa only [hc,wmul (by decide : (3:ℕ) ≠ 0) oddC.pos.ne',wthree] using lower

private theorem grow {d q : ℕ} (hd : Odd d) (hq : Odd q) :
    w (2^d+1) + (if q%3≠1 then 1 else 0) ≤ w (2^(d*q)+1) := by
  obtain ⟨v,hv,hr⟩ := odd_quotient (2^d) q (pow_two_mod_three hd) (Nat.odd_iff.mp hq)
  have hvOdd : Odd v := by
    apply (Nat.odd_mul.mp (_ : Odd ((2^d+1)*v))).2
    rw [← hv,← pow_mul]
    exact ((by decide : Even (2:ℕ)).pow_of_ne_zero (hd.mul hq).pos.ne').add_one
  rw [pow_mul,hv,wmul (by positivity) hvOdd.pos.ne']
  split_ifs with h
  · exact Nat.add_le_add_left (odd_mark hvOdd (by omega)) _
  · omega

private theorem grow_pow {d q : ℕ} (hd : Odd d) (hq : Odd q) (e : ℕ) :
    w (2^d+1) + (if q%3≠1 then e else 0) ≤ w (2^(d*q^e)+1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have next := grow (hd.mul (hq.pow (n:=e))) hq
    rw [pow_succ,← mul_assoc]
    split_ifs at * <;> omega

private theorem grow_product (P : Finset ℕ) (v : ℕ → ℕ) (hp : ∀ q ∈ P, Odd q)
    {d : ℕ} (hd : Odd d) :
    w (2^d+1) + (∑ q ∈ P, if q%3≠1 then v q else 0) ≤
      w (2^(d*∏ q ∈ P, q^(v q))+1) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    have hPo : ∀ p ∈ P, Odd p := fun p h => hp p (by simp [h])
    have aux : Odd (∏ p ∈ P, p^(v p)) := by
      apply Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one
      exact fun p h => (hPo p h).pow
    have next := grow_pow (hd.mul aux) (hp q (by simp)) (v q)
    rw [prod_insert hq,sum_insert hq,mul_left_comm d,mul_comm _ (d*_)]
    have prev := ih hPo
    omega

/-- The simultaneous lower bound for the seed at an arbitrary odd exponent.
For primes in the exponent, "not one modulo three" means either 3 itself
or a prime equal to two modulo three. -/
theorem simultaneous_seed {a : ℕ} (ha : Odd a) :
    2^a.primeFactors.card + (∑ q ∈ a.primeFactors,
      if q%3≠1 then a.factorization q-1 else 0) ≤ w (2^a+1) := by
  let t := ∏ p ∈ a.primeFactors, p
  have ht : Odd t := ha.of_dvd_nat (Nat.prod_primeFactors_dvd a)
  have oddBases : ∀ q ∈ a.primeFactors, Odd q :=
    fun q h => ha.of_dvd_nat (Nat.mem_primeFactors.mp h).2.1
  have lower := squarefree_seed ht
  have same : t.primeFactors = a.primeFactors := Nat.primeFactors_prod_primeFactors a
  rw [same] at lower
  have upper := grow_product a.primeFactors (fun p => a.factorization p-1) oddBases ht
  have power : t*(∏ p ∈ a.primeFactors, p^(a.factorization p-1)) = a := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization ha.pos.ne']
    change (∏ p ∈ a.primeFactors, p) * _ = _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p h
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp h
    have pos := pr.factorization_pos_of_dvd ha.pos.ne' div
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel pos]
  rw [power] at upper
  omega

/-- Each further occurrence of an exponent prime in classes zero and two
modulo three spends one additional unit of the same marked core budget. -/
theorem simultaneous_core {a c u : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (seed : 2^a+1 ∣ u)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p) :
    2^a.primeFactors.card + (∑ q ∈ a.primeFactors,
      if q%3≠1 then a.factorization q-1 else 0) ≤ 1+w c :=
  (simultaneous_seed ha).trans (seed_cap hc hS seed balance)

end Erdos1052.OddExponentMultiplicity
