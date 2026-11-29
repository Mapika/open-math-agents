import OMAStatements.S_oeis_a130654

/-!
# Adamchuk's conjecture and diagonal irregular pairs

Away from two, no prime can divide the common numerator factor unless it lies
on a diagonal irregular branch of order two. This proof uses the factorial and
lifting-the-exponent valuations and von Staudt–Clausen. H1 is the standard
order-two Kummer divisibility congruence. H2 is the remaining inequality
restricted to the diagonal obstruction related to Morishima's conjecture.
For the diagonal equivalence see Kellner, The structure of Bernoulli numbers,
Theorem 5.1 and remarks after Corollary 5.2 (arXiv:math/0411498).
-/

namespace Adamchuk

theorem num_div_gcd (q : ℚ) (d : ℕ) (hd : 0<d) :
    q.num = (Nat.gcd q.num.natAbs d : ℤ) * (q/(d:ℚ)).num := by
  have e := Rat.num_mul_num_eq_num_mul_gcd q (d:ℚ)⁻¹
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have sn : ((d:ℚ)⁻¹).num = 1 := by
    rw [Rat.num_inv]
    simp [Int.sign_eq_one_iff_pos.mpr (by exact_mod_cast hd : (0:ℤ)<d)]
  have sd : ((d:ℚ)⁻¹).den = d := by simp [Rat.den_inv_of_ne_zero hdq]
  rw [sn,sd,mul_one,← div_eq_mul_inv,Nat.mul_comm q.den d,
      Nat.Coprime.gcd_mul_right_cancel_right _ q.reduced.symm,mul_comm] at e
  exact e

theorem power_of_no_odd (q : ℚ) (d : ℕ) (hd : 0<d)
    (h : ∀ p : ℕ, p.Prime → p≠2 → p∣d → ¬p∣q.num.natAbs) :
    ∃ m : ℕ, q.num=(2:ℤ)^m*(q/(d:ℚ)).num := by
  have f := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (Nat.gcd_pos_of_pos_right q.num.natAbs hd).ne'
    (by intro p hp hpd;by_contra h2;exact h p hp h2 (hpd.trans (Nat.gcd_dvd_right _ _)) (hpd.trans (Nat.gcd_dvd_left _ _)))
  refine ⟨(q.num.natAbs.gcd d).primeFactorsList.length, ?_⟩
  have e := num_div_gcd q d hd
  conv at e => rhs; lhs; rw [f]
  exact_mod_cast e

theorem factorial_lower {p m : ℕ} [Fact p.Prime] :
    m ≤ padicValNat p (p*m).factorial := by
  rw [padicValNat_factorial_mul]
  omega

theorem small_power {p m : ℕ} [Fact p.Prime] (hp : 5≤p) (hm : 0 < m) :
    padicValNat p (4^m-1) < m := by
  have h4 : 1 < 4^m := Nat.one_lt_pow hm.ne' (by decide)
  have dvd := @pow_padicValNat_dvd p (4^m-1)
  have low := Nat.le_of_dvd (by omega : 0<4^m-1) dvd
  by_contra! h
  have mid := Nat.pow_le_pow_right (by omega : 0<p) h
  have eq := Nat.pow_le_pow_left (by omega : 4≤p) m
  omega

theorem val_bound {p m : ℕ} [Fact p.Prime] (hp : 5≤p) (hm : 0 < m) :
    padicValNat p (4^(p*m)-1) ≤ padicValNat p (4^m-1)+1 := by
  have pp : p.Prime := Fact.out
  have oddp := pp.odd_of_ne_two (by omega)
  have h4 : 1 < 4^m := Nat.one_lt_pow hm.ne' (by decide)
  have h4p : 1 ≤ (4^m)^p := Nat.succ_le_of_lt (by positivity)
  have hnd : ¬p∣4 := fun h => by have := Nat.le_of_dvd (by decide : 0<4) h;omega
  rw [Nat.mul_comm p m, pow_mul]
  by_cases h : p∣4^m-1
  · have e := padicValNat.pow_sub_pow oddp h4 h
        (fun h => hnd (pp.dvd_of_dvd_pow h)) (n:=p) pp.ne_zero
    simpa [padicValNat_self] using e.le
  · have hd : ¬p∣(4^m)^p-1 := by
      intro a
      apply h
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h4.le]
      have z := (ZMod.natCast_eq_zero_iff _ _).2 a
      rw [Nat.cast_sub h4p,Nat.cast_pow,ZMod.pow_card] at z
      exact z
    simp [padicValNat.eq_zero_of_not_dvd hd]

theorem val_small {p m : ℕ} [Fact p.Prime] (hp : 5≤p) (hm : 2 ≤ m) :
    padicValNat p m+2 ≤ m := by
  have p0 : 0 < p := by omega
  have h := Nat.le_of_dvd (by omega : 0 < m) (@pow_padicValNat_dvd p m)
  generalize hv : padicValNat p m = v at *
  cases v with
  | zero => omega
  | succ v =>
    have z := Nat.lt_pow_self (a:=p) (n:=v) (by omega)
    rw [pow_succ] at h
    nlinarith [Nat.zero_le v]

theorem absorb {p n : ℕ} [Fact p.Prime] (hp : 5≤p) (hn : 0<n) (hpn : p∣n) :
    padicValNat p (4^n-1) + padicValNat p (2*n) +1 ≤ padicValNat p (2*n).factorial := by
  obtain ⟨m,rfl⟩ := hpn
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have nd : ¬p∣2 := by intro d; have := Nat.le_of_dvd (by decide : 0<2) d;omega
  have pn : p ≠ 0 := by omega
  rw [padicValNat.mul (by decide) (Nat.mul_ne_zero pn hm.ne'),
      padicValNat.eq_zero_of_not_dvd nd,zero_add, padicValNat.mul pn hm.ne',padicValNat_self]
  have lb : 2*m ≤ padicValNat p (2*(p*m)).factorial := by simpa [Nat.mul_left_comm] using factorial_lower (p:=p) (m:=2*m)
  by_cases he : m=1
  · subst m
    have e : ¬p∣(4^p-1) := by
      intro a
      have z := (ZMod.natCast_eq_zero_iff _ _).2 a
      rw [Nat.cast_sub (show 1≤4^p from Nat.succ_le_of_lt (by positivity)),Nat.cast_pow,ZMod.pow_card] at z
      have h : p∣3 := (ZMod.natCast_eq_zero_iff _ _).1 (by norm_num at z ⊢;exact_mod_cast z)
      have := Nat.le_of_dvd (by decide : 0<3) h
      omega
    simp [e,padicValNat.eq_zero_of_not_dvd e] at *
    omega
  · have s := small_power hp hm
    have g := val_bound hp hm
    have t := val_small hp (show 2 ≤ m by omega)
    omega
end Adamchuk

namespace Adamchuk
open OMA.S_oeis_a130654

/-- The principal branch valuation in von Staudt–Clausen. The common-denominator method for two
appears in the accepted A131262 proof, PR 51188. -/
theorem bern_principal {q k : ℕ} [Fact q.Prime] (hk : 0<k) (divides : q-1∣2*k) :
    bernoulli (2*k) ≠ 0 ∧ padicValRat q (bernoulli (2*k)) = -1 := by
  have qp : q.Prime := Fact.out
  have le := Nat.le_of_dvd (by omega : 0<2*k) divides
  have qq : (q:ℚ)≠0 := by exact_mod_cast qp.ne_zero
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  have mem : q ∈ (Finset.range (2*k+2)).filter (fun p => p.Prime ∧ (p-1)∣2*k) := by
    rw [Finset.mem_filter,Finset.mem_range]; exact ⟨by omega,qp,divides⟩
  rw [←Finset.add_sum_erase _ _ mem] at hz
  have hclear : ∃ b:ℕ, ¬q∣b ∧ ∃ a:ℤ,
      (∑ p ∈ ((Finset.range (2*k+2)).filter (fun p => p.Prime ∧ (p-1)∣2*k)).erase q,(1:ℚ)/p)*b=a := by
    apply Finset.sum_induction _ (fun x:ℚ => ∃ b:ℕ, ¬q∣b ∧ ∃ a:ℤ, x*b=a)
    · rintro x y ⟨b,hb,a,ha⟩ ⟨b',hb',a',ha'⟩
      refine ⟨b*b',fun h => (qp.dvd_mul.mp h).elim hb hb',a*b'+a'*b,?_⟩
      push_cast; rw [←ha,←ha'];ring
    · exact ⟨1,qp.not_dvd_one,0,by simp⟩
    · intro p hp
      simp only [Finset.mem_erase,Finset.mem_filter] at hp
      have nd : ¬q∣p := by
        intro d
        exact hp.1 ((Nat.prime_dvd_prime_iff_eq qp hp.2.2.1).mp d).symm
      refine ⟨p,nd,1,?_⟩
      have pn : (p:ℚ)≠0 := by exact_mod_cast hp.2.2.1.ne_zero
      field_simp;norm_num
  obtain ⟨b,hb,a,ha⟩ := hclear
  have b0 : b≠0 := by rintro rfl;exact hb (dvd_zero _)
  have d0 : ((q*b:ℕ):ℚ)≠0 := by exact_mod_cast Nat.mul_ne_zero qp.ne_zero b0
  let c : ℤ := q*z*b-b-q*a
  have ce : bernoulli (2*k)= (c:ℚ)/((q*b:ℕ):ℚ) := by
    apply (eq_div_iff d0).2
    dsimp [c]; push_cast; rw [←ha,hz];field_simp;ring
  have cnd : ¬(q:ℤ)∣c := by
    intro h
    have hn : ¬(q:ℤ)∣(b:ℤ) := by exact_mod_cast hb
    apply hn
    obtain ⟨j,hj⟩ := h
    exact ⟨z*b-a-j,by dsimp [c] at hj;linarith⟩
  have c0 : (c:ℚ)≠0 := by
    intro h;have eq : c=0 := by exact_mod_cast h
    exact cnd (eq ▸ dvd_zero _)
  rw [ce]
  refine ⟨div_ne_zero c0 d0,?_⟩
  rw [padicValRat.div c0 d0,padicValRat.of_int,padicValRat.of_nat,
      padicValInt.eq_zero_of_not_dvd cnd,padicValNat.mul qp.ne_zero b0,padicValNat_self,
      padicValNat.eq_zero_of_not_dvd hb]
  norm_num

theorem num_pos (q : ℚ) {p : ℕ} [Fact p.Prime] (hq : q≠0) (h : p∣q.num.natAbs) :
    0 < padicValRat p q := by
  have hp : p.Prime := Fact.out
  have nd : ¬p∣q.den := by
    intro d;have hg := Nat.dvd_gcd h d
    rw [q.reduced.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have pos : 1 ≤ padicValNat p q.num.natAbs := by
    apply (padicValNat_dvd_iff_le (show q.num.natAbs≠0 by simpa using Rat.num_ne_zero.mpr hq)).mp
    simpa using h
  change 0 < (padicValNat p q.num.natAbs : ℤ) - padicValNat p q.den
  rw [padicValNat.eq_zero_of_not_dvd nd]
  omega

theorem tangent_val {p n : ℕ} [Fact p.Prime] (hp : 2<p) (hn : 0<n)
    (hb : bernoulli (2*n)≠0) :
    padicValRat p (tangentCoeff n) =
      padicValNat p (4^n-1) + padicValRat p (bernoulli (2*n)) - padicValNat p (2*n).factorial := by
  have pp : p.Prime := Fact.out
  have nv : ¬p∣4 := by
    intro h
    have d : p∣(2:ℕ)^2 := by simpa using h
    have := Nat.le_of_dvd (by decide : 0<2) (pp.dvd_of_dvd_pow d)
    omega
  have hv : padicValRat p 4 = 0 := by rw [show (4:ℚ)=((4:ℕ):ℚ) from rfl,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nv];simp
  have pos : 1 < (4:ℕ)^n := Nat.one_lt_pow hn.ne' (by decide)
  have c : (4:ℚ)^n-1=((4^n-1:ℕ):ℚ) := by rw [Nat.cast_sub pos.le];push_cast;ring
  have nz : (4:ℚ)^n-1≠0 := by rw [c];exact_mod_cast Nat.sub_ne_zero_of_lt pos
  have pz : (4:ℚ)^n≠0 := by positivity
  have sz : (-1:ℚ)^(n-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have fz : (((2*n).factorial:ℕ):ℚ)≠0 := by positivity
  unfold tangentCoeff
  rw [padicValRat.div (mul_ne_zero (mul_ne_zero (mul_ne_zero sz pz) nz) hb) fz,
      padicValRat.mul (mul_ne_zero (mul_ne_zero sz pz) nz) hb,
      padicValRat.mul (mul_ne_zero sz pz) nz,padicValRat.mul sz pz,
      padicValRat.pow, padicValRat.pow,padicValRat.neg,padicValRat.one,hv,c,
      padicValRat.of_nat,padicValRat.of_nat]
  ring
end Adamchuk


namespace OMA.R_oeis_a130654_R1
open OMA.S_oeis_a130654

/-- The order-two Kummer congruence for divided Bernoulli numbers away from the principal branch. -/
def H1 : Prop := ∀ p a b : ℕ, p.Prime → 5≤p → 4≤a → 4≤b → ¬(p-1)∣a →
    a ≡ b [MOD p*(p-1)] →
    2 ≤ padicValRat p (bernoulli a / a) → 2 ≤ padicValRat p (bernoulli b / b)

/-- Only a prime on a diagonal order-two irregular branch can require a high-valuation bound. -/
def H2 : Prop := ∀ p m : ℕ, p.Prime → 5≤p → 0 < m →
    let l := 2*m%(p-1)
    0<l → 2 ≤ padicValRat p (bernoulli (p*l) / ((p*l:ℕ):ℚ)) →
      padicValRat p (bernoulli (2*(p*m))) + padicValNat p (4^(p*m)-1) ≤
        padicValNat p (2*(p*m)).factorial

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130654.main := by
  intro kum residual n hn
  have hB := (Adamchuk.bern_principal (q:=3) hn (by simp)).1
  have tpos : tangentCoeff n ≠ 0 := by
    unfold tangentCoeff
    have h : 1<(4:ℚ)^n := one_lt_pow₀ (by norm_num) hn.ne'
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by positivity)) (sub_ne_zero.mpr h.ne')) hB) (by positivity)
  apply Adamchuk.power_of_no_odd (tangentCoeff n) (2*n) (by omega)
  intro p pp ne hdiv hbad
  let : Fact p.Prime := ⟨pp⟩
  have pn : p∣n := (pp.dvd_mul.mp hdiv).resolve_left (fun h => ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  have pos := Adamchuk.num_pos _ tpos hbad
  have pbig := pp.two_le
  have val := Adamchuk.tangent_val (p:=p) (by omega : 2<p) hn hB
  by_cases ht : p=3
  · subst p
    have hh := (Adamchuk.bern_principal (q:=3) hn (by simp)).2
    have lte := padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1) (by decide) (by decide)
      (by decide) (by decide) hn.ne'
    norm_num [padicValNat_self] at lte
    have fd : padicValNat 3 n ≤ padicValNat 3 (2*n).factorial := by
      apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
      exact pow_padicValNat_dvd.trans (Nat.dvd_factorial hn (by omega))
    omega
  · have hp : 5≤p := by
      rcases pp.eq_two_or_odd with eq|odd
      · contradiction
      · omega
    have env := Adamchuk.absorb hp hn pn
    have nz : (((2*n):ℕ):ℚ)≠0 := by positivity
    have vb : padicValRat p (bernoulli (2*n)/((2*n:ℕ):ℚ)) =
        padicValRat p (bernoulli (2*n)) - padicValNat p (2*n) := by
      rw [padicValRat.div hB nz,padicValRat.of_nat]
    have hi : 2 ≤ padicValRat p (bernoulli (2*n)/((2*n:ℕ):ℚ)) := by omega
    have branch : ¬(p-1)∣2*n := by
      intro h
      have hv := (Adamchuk.bern_principal hn h).2
      omega
    obtain ⟨m,rfl⟩ := pn
    have mpos : 0 < m := Nat.pos_of_mul_pos_left hn
    let l := 2*m%(p-1)
    have lp : 0<l := by
      by_contra! h
      have d := Nat.dvd_of_mod_eq_zero (show 2*m%(p-1)=0 by omega)
      exact branch (by simpa [Nat.mul_left_comm] using dvd_mul_of_dvd_right d p)
    have hmod : 2*(p*m) ≡ p*l [MOD p*(p-1)] := by
      simpa [l,Nat.mul_left_comm] using (Nat.mod_modEq (2*m) (p-1)).symm.mul_left' p
    have diag := kum p (2*(p*m)) (p*l) pp hp (by nlinarith) (by nlinarith) branch hmod hi
    have hh := residual p m pp hp mpos lp diag
    omega
end OMA.R_oeis_a130654_R1

namespace Adamchuk

/-- The classical nonexistence of a diagonal order-two irregular pair of Morishima. -/
def Morishima : Prop := ∀ p l : ℕ, p.Prime → 5 ≤ p → Even l → 2 ≤ l → l ≤ p-3 →
  ¬ p^3 ∣ (bernoulli (p*l)).num.natAbs

theorem of_morishima (kummer : OMA.R_oeis_a130654_R1.H1) (mor : Morishima) :
    type_of% @OMA.S_oeis_a130654.main := by
  apply OMA.R_oeis_a130654_R1.main kummer
  intro p m pp hp hm l hl h
  let : Fact p.Prime := ⟨pp⟩
  have oddp := pp.odd_of_ne_two (by omega)
  have he : Even (p-1) := by obtain ⟨j,hj⟩ := oddp;exact ⟨j,by omega⟩
  have el : Even l := by
    change Even (2*m%(p-1))
    rw [Nat.even_iff,Nat.mod_mod_of_dvd _ he.two_dvd]
    simp
  have lim : l < p-1 := Nat.mod_lt _ (by omega)
  have bounds : 2 ≤ l ∧ l ≤ p-3 := by obtain ⟨j,hj⟩:=el;obtain ⟨t,ht⟩:=he;omega
  exfalso
  apply mor p l pp hp el bounds.1 bounds.2
  have bn : bernoulli (p*l)≠0 := by
    intro hz;rw [hz,zero_div,padicValRat.zero] at h;omega
  have np : p*l≠0 := Nat.mul_ne_zero pp.ne_zero hl.ne'

  have v : 1 ≤ padicValNat p (p*l) := (padicValNat_dvd_iff_le np).mp (by simp)
  rw [padicValRat.div bn (by exact_mod_cast np),padicValRat.of_nat] at h
  change 2 ≤ (padicValNat p (bernoulli (p*l)).num.natAbs : ℤ) - padicValNat p (bernoulli (p*l)).den -
    padicValNat p (p*l) at h
  apply (padicValNat_dvd_iff_le (show (bernoulli (p*l)).num.natAbs≠0 by simpa using Rat.num_ne_zero.mpr bn)).mpr
  omega
end Adamchuk

/-!
# Kummer's order-two Bernoulli congruence

Multiply Faulhaber's power sum by a nonprincipal unit factor and permute the
residues of a sufficiently divisible modulus. The linear part of the binomial
expansion gives an integral sum depending only on the exponent modulo p(p−1).
Euler's theorem and a primitive unit modulo p finish the valuation transfer.
This formalizes the classical congruence used for Adamchuk's problem.
-/


namespace KummerTwo
open Finset

/-- Congruence of rational numbers modulo the integral multiples of a positive modulus. -/
def Rel (D : ℕ) (x y : ℚ) : Prop := ∃ z : ℤ, x-y = (D:ℚ)*z

theorem rel_refl (D) (x:ℚ) : Rel D x x := ⟨0,by simp⟩
theorem rel_symm {D x y} : Rel D x y → Rel D y x := by
  rintro ⟨z,h⟩;refine ⟨-z,?_⟩;push_cast;linarith
theorem rel_trans {D x y z} : Rel D x y → Rel D y z → Rel D x z := by
  rintro ⟨a,h⟩ ⟨b,k⟩;refine ⟨a+b,?_⟩;push_cast;linear_combination h+k
theorem rel_add {D w x y z} : Rel D w x → Rel D y z → Rel D (w+y) (x+z) := by
  rintro ⟨a,h⟩ ⟨b,k⟩;refine ⟨a+b,?_⟩;push_cast;linear_combination h+k
theorem rel_scale {D x y} (a : ℤ) : Rel D x y → Rel D (a*x) (a*y) := by
  rintro ⟨b,h⟩;refine ⟨a*b,?_⟩;push_cast;linear_combination (a:ℚ)*h
theorem rel_sum {ι : Type*} (s : Finset ι) {x y : ι→ℚ} {D}
    (h : ∀ i∈s, Rel D (x i) (y i)) : Rel D (∑ i∈s,x i) (∑ i∈s,y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel_refl]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact rel_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

def powerMean (a M : ℕ) : ℚ := (∑ i∈range M,(i:ℚ)^a)/((a:ℚ)*M)

theorem faulhaber (D a : ℕ) (hd : 0<D) (ha : 0<a) :
    ∃ d : ℕ, 0<d ∧ ∀ M:ℕ, 0<M → d∣M → Rel D (powerMean a M) (bernoulli a / a) := by
  let C (i:ℕ) : ℚ := bernoulli i * (a+1).choose i / ((a+1:ℕ):ℚ) / a
  let L := ∏ i∈range a, (C i).den
  refine ⟨D*L,Nat.mul_pos hd (Finset.prod_pos fun _ _ => Rat.den_pos _),?_⟩
  intro M hm hdiv
  have M0 : (M:ℚ)≠0 := by positivity
  have A0 : (a:ℚ)≠0 := by positivity
  have P0 : ((a+1:ℕ):ℚ)≠0 := by positivity
  have E : powerMean a M = ∑ i∈range (a+1), C i*(M:ℚ)^(a-i) := by
    rw [powerMean,sum_range_pow,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have ile := Finset.mem_range.mp hi
    rw [show a+1-i=(a-i)+1 by omega,pow_succ]
    dsimp [C]
    field_simp;push_cast;rfl
  have ca : C a = bernoulli a / a := by
    dsimp [C];rw [Nat.choose_succ_self_right];field_simp
  rw [E,sum_range_succ,tsub_self,pow_zero,mul_one,ca]
  have e : Rel D (∑ i∈range a,C i*(M:ℚ)^(a-i)) 0 := by
    have z (i:ℕ) (hi : i∈range a) : Rel D (C i*(M:ℚ)^(a-i)) 0 := by
      have d : D*(C i).den ∣ M :=
        (Nat.mul_dvd_mul_left D (Finset.dvd_prod_of_mem (fun j => (C j).den) hi)).trans hdiv
      obtain ⟨t,ht⟩ := d
      have lt := Finset.mem_range.mp hi
      refine ⟨(C i).num*t*(M:ℤ)^(a-i-1),?_⟩
      have cz := (C i).num_div_den
      have den : ((C i).den:ℚ) ≠ 0 := by exact_mod_cast (C i).den_nz
      rw [show a-i=(a-i-1)+1 by omega,pow_succ,sub_zero]
      conv_lhs => lhs; rw [←cz]
      push_cast
      have ht' : (M:ℚ)= D*(C i).den*t := by exact_mod_cast ht
      field_simp
      rw [ht']; ring
    simpa using rel_sum (range a) z
  simpa using rel_add e (rel_refl D (bernoulli a/a))
end KummerTwo

namespace KummerTwo
open Finset
theorem sum_perm (M c : ℕ) (h : c.Coprime M) (f:ℕ→ℚ) :
    (∑ i∈range M,f ((c*i)%M)) = ∑ i∈range M,f i := by
  by_cases hm : 0<M
  · let g (i : Fin M) : Fin M := ⟨(c*i.val)%M,Nat.mod_lt _ hm⟩
    have inj : Function.Injective g := by
      intro i j hij
      have eq : c*i.val≡c*j.val [MOD M] := congrArg Fin.val hij
      have e := Nat.ModEq.cancel_left_of_coprime h.symm eq
      apply Fin.ext
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using e
    let E := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
    rw [←Fin.sum_univ_eq_sum_range (fun i => f (c*i%M)),←Fin.sum_univ_eq_sum_range f]
    exact E.sum_comp (fun i : Fin M => f i.val)
  · obtain rfl : M=0 := by omega
    simp

theorem binomial_two (x t:ℤ) (k:ℕ) :
    ∃ z:ℤ, (x+t)^(k+1)=x^(k+1)+(k+1:ℕ)*t*x^k+t^2*z := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨x*z+(k+1:ℕ)*x^k+t*z,?_⟩
    rw [pow_succ (x+t) (k+1),hz]
    push_cast
    ring

theorem perm_term (D M c i a : ℕ) (hm:0<M) (ha:0<a) (hd:D*a∣M) :
    Rel D ((((c*i:ℕ):ℚ)^a-(((c*i)%M:ℕ):ℚ)^a)/((a:ℚ)*M))
      ((((c*i)/M:ℕ):ℚ)*(((c*i)%M:ℕ):ℚ)^(a-1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let q := c*i/M
  let r := c*i%M
  have E : (c*i:ℕ)=r+M*q := (Nat.mod_add_div _ _).symm
  obtain ⟨u,hu⟩ := hd
  obtain ⟨z,hz⟩ := binomial_two (r:ℤ) ((M:ℤ)*q) k
  refine ⟨u*(q:ℤ)^2*z,?_⟩
  change (((c*i:ℕ):ℚ)^(k+1)-(r:ℚ)^(k+1))/((k+1:ℕ)* (M:ℚ))-(q:ℚ)*r^((k+1)-1)=_
  have e : ((c*i:ℕ):ℚ) = (r:ℚ)+M*q := by exact_mod_cast E
  have hz' : ((r:ℚ)+(M:ℚ)*q)^(k+1)=(r:ℚ)^(k+1)+(k+1:ℕ)*((M:ℚ)*q)*r^k+((M:ℚ)*q)^2*z := by exact_mod_cast hz
  have hu' : (M:ℚ)=(D:ℚ)*(k+1:ℕ)*u := by exact_mod_cast hu
  rw [e,hz']
  simp only [Nat.add_sub_cancel,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  have M0 : (M:ℚ)≠0 := by positivity
  have A0 : ((k+1:ℕ):ℚ)≠0 := by positivity
  field_simp
  linear_combination (M:ℚ)*(q:ℚ)^2*(z:ℚ)*hu'

theorem perm_mean (D M c a : ℕ) (hm:0<M) (ha:0<a) (hd:D*a∣M) (cop:c.Coprime M) :
    Rel D (((c:ℚ)^a-1)*powerMean a M)
      (∑ i∈range M,(((c*i)/M:ℕ):ℚ)*(((c*i)%M:ℕ):ℚ)^(a-1)) := by
  convert rel_sum (range M) (fun i _ => perm_term D M c i a hm ha hd) using 1
  rw [←Finset.sum_div, Finset.sum_sub_distrib,sum_perm M c cop (fun r => (r:ℚ)^a)]
  simp only [Nat.cast_mul,mul_pow,←Finset.mul_sum]
  unfold powerMean
  ring
end KummerTwo

namespace KummerTwo
open Finset
theorem generator (p M:ℕ) [Fact p.Prime] (hm:0<M) (hd:p∣M) :
    ∃ c:ℕ, c.Coprime M ∧ ∀ a:ℕ, ¬(p-1)∣a → ¬p∣c^a-1 := by
  have : NeZero M := ⟨hm.ne'⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  obtain ⟨u,eu⟩ := ZMod.unitsMap_surjective hd g
  let c := (u:ZMod M).val
  have eM : (c:ZMod M) = u := ZMod.natCast_zmod_val _
  have ep : (c:ZMod p) = g := by
    have h := congrArg (fun x:(ZMod p)ˣ => (x:ZMod p)) eu
    rw [ZMod.unitsMap_def] at h
    change ZMod.castHom hd (ZMod p) (u:ZMod M) = _ at h
    rw [←eM,map_natCast] at h
    exact h
  have cp : c.Coprime M := (ZMod.isUnit_iff_coprime c M).mp (eM ▸ u.isUnit)
  refine ⟨c,cp,?_⟩
  intro a hna d
  have hc : c≠0 := by
    intro e;rw [e,Nat.cast_zero] at ep
    exact g.ne_zero ep.symm
  have hpos := Nat.pow_pos (Nat.pos_of_ne_zero hc) (n:=a)
  have h1 : ((c^a-1:ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).2 d
  rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one,ep,sub_eq_zero] at h1
  have e : g^a=1 := Units.ext (by simpa using h1)
  have H := orderOf_dvd_of_pow_eq_one e
  rw [hg,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out] at H
  exact hna H

theorem exponent_transfer (p a b r:ℕ) (hp:p.Prime) (ha:4≤a) (hb:4≤b)
    (h:a≡b [MOD p*(p-1)]) : r^(a-1)≡r^(b-1) [MOD p^2] := by
  by_cases hd : p∣r
  · have H (k:ℕ) (hk:4≤k) : p^2∣r^(k-1) :=
      (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow r (by omega))
    exact (Nat.modEq_zero_iff_dvd.mpr (H a ha)).trans (Nat.modEq_zero_iff_dvd.mpr (H b hb)).symm
  · have c : r.Coprime (p^2) := (hp.coprime_iff_not_dvd.mpr hd).symm.pow_right 2
    let u := ZMod.unitOfCoprime r c
    have o := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)
    rw [Nat.totient_prime_pow hp (by decide : 0<2)] at o
    simp at o
    have ex := Nat.ModEq.of_dvd o (Nat.ModEq.sub_right (by omega : 1≤a) (by omega : 1≤b) h)
    have e : u^(a-1)=u^(b-1) := by rw [←pow_mod_orderOf u (a-1),←pow_mod_orderOf u (b-1),show (a-1)%orderOf u=(b-1)%orderOf u from ex]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [u] using congrArg (fun v:(ZMod (p^2))ˣ => (v:ZMod (p^2))) e

theorem rel_pow {D x y : ℕ} (h:x≡y [MOD D]) : Rel D (x:ℚ) (y:ℚ) := by
  obtain ⟨z,hz⟩ := h.symm.dvd
  exact ⟨z,by exact_mod_cast hz⟩
end KummerTwo

namespace KummerTwo
open Finset

theorem direct_rel (p a b : ℕ) (hp:p.Prime) (ha:4≤a) (hb:4≤b)
    (eq:a≡b [MOD p*(p-1)]) : ∃ c:ℕ, (∀ k:ℕ, ¬(p-1)∣k → ¬p∣c^k-1) ∧
      Rel (p^2) (((c:ℚ)^a-1)*(bernoulli a/a)) (((c:ℚ)^b-1)*(bernoulli b/b)) := by
  have : Fact p.Prime := ⟨hp⟩
  have pp : 0 < p := hp.pos
  obtain ⟨da,pa,fa⟩ := faulhaber (p^2) a (by positivity) (by omega)
  obtain ⟨db,pb,fb⟩ := faulhaber (p^2) b (by positivity) (by omega)
  have apos : 0<a := by omega
  have bpos : 0<b := by omega
  let M := p^2*a*b*da*db
  have hm : 0<M := by dsimp [M]; positivity
  have hd : p∣M := ⟨p*a*b*da*db,by dsimp [M]; ring⟩
  obtain ⟨c,cop,hunit⟩ := generator p M hm hd
  refine ⟨c,hunit,?_⟩
  have F (i : ℕ) (hi : 0 < i) (fd:Rel (p^2) (powerMean i M) (bernoulli i/i))
      (mult:p^2*i∣M) :
      Rel (p^2) (((c:ℚ)^i-1)*(bernoulli i/i))
        (∑ j∈range M,(((c*j)/M:ℕ):ℚ)*(((c*j)%M:ℕ):ℚ)^(i-1)) := by
    have S := rel_scale ((c:ℤ)^i-1) (rel_symm fd)
    push_cast at S
    exact rel_trans S (perm_mean _ _ _ _ hm hi mult cop)
  have A := F a (by omega) (fa M hm ⟨p^2*a*b*db,by dsimp [M];ring⟩) ⟨b*da*db,by dsimp [M];ring⟩
  have B := F b (by omega) (fb M hm ⟨p^2*a*b*da,by dsimp [M];ring⟩) ⟨a*da*db,by dsimp [M];ring⟩
  apply rel_trans A
  apply (rel_trans · (rel_symm B))
  apply rel_sum
  intro j _
  have H := rel_scale (((c*j)/M:ℕ):ℤ) (rel_pow (exponent_transfer p a b ((c*j)%M) hp ha hb eq))
  simpa only [Int.cast_natCast,Nat.cast_pow] using H

theorem valuation_transfer (p:ℕ) [Fact p.Prime] (x y:ℚ) (hy:y≠0)
    (h:Rel (p^2) x y) (hx:2≤padicValRat p x) : 2≤padicValRat p y := by
  obtain ⟨z,hz⟩ := h
  by_cases h0 : z=0
  · subst z; simp only [Int.cast_zero,mul_zero,sub_eq_zero] at hz; rwa [←hz]
  have pp : (p:ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have pz : (z:ℚ)≠0 := by exact_mod_cast h0
  have e : y=x + -((p:ℚ)^2*(z:ℚ)) := by push_cast at hz;linarith
  have v := padicValRat.min_le_padicValRat_add (p:=p) (e ▸ hy)
  rw [←e] at v
  apply le_trans (le_min hx ?_) v
  rw [padicValRat.neg,padicValRat.mul (pow_ne_zero _ pp) pz,padicValRat.pow,padicValRat.self (Fact.out : p.Prime).one_lt,padicValRat.of_int]
  omega

theorem kummer_two (p a b:ℕ) (hp:p.Prime) (hp5:5≤p) (ha:4≤a) (hb:4≤b)
    (np:¬(p-1)∣a) (eq:a≡b [MOD p*(p-1)]) (hx:2≤padicValRat p (bernoulli a/a)) :
    2≤padicValRat p (bernoulli b/b) := by
  have : Fact p.Prime := ⟨hp⟩
  have ax : bernoulli a/a≠0 := by intro e;rw [e,padicValRat.zero] at hx;omega
  have ea : Even a := by
    rcases Nat.even_or_odd a with he|ho
    · exact he
    · exact False.elim (ax (by simp [bernoulli_eq_zero_of_odd ho (by omega)]))
  have small := Nat.ModEq.of_dvd (dvd_mul_left (p-1) p) eq
  have ev : 2∣p-1 := by obtain ⟨t,et⟩ := hp.odd_of_ne_two (by omega); exact ⟨t,by omega⟩
  have h2 := Nat.ModEq.of_dvd ev small
  have eb : Even b := by rw [Nat.even_iff] at ea ⊢; exact (show b%2=a%2 from h2.symm).trans ea
  obtain ⟨t,ht⟩ := eb
  have bx : bernoulli b/b≠0 := by
    apply div_ne_zero _ (by positivity)
    rw [show b=2*t by omega]
    exact (Adamchuk.bern_principal (q:=3) (by omega) (by simp)).1
  have nq : ¬(p-1)∣b := fun d => np ((small.dvd_iff (dvd_refl _)).mpr d)
  obtain ⟨c,hunit,hr⟩ := direct_rel p a b hp ha hb eq
  have F (k:ℕ) (hk:0<k) (hn:¬(p-1)∣k) :
      (c:ℚ)^k-1≠0 ∧ padicValRat p ((c:ℚ)^k-1)=0 := by
    have nd := hunit k hn
    have cz : c≠0 := by rintro rfl;simp [hk.ne'] at nd
    have pos := Nat.pow_pos (Nat.pos_of_ne_zero cz) (n:=k)
    have cast : ((c^k-1:ℕ):ℚ)=(c:ℚ)^k-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_pow]
    rw [←cast]
    refine ⟨by exact_mod_cast (show c^k-1≠0 by rintro h;exact nd (h ▸ dvd_zero _)),?_⟩
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd];rfl
  obtain ⟨na,va⟩ := F a (by omega) np
  obtain ⟨nb,vb⟩ := F b (by omega) nq
  have v := valuation_transfer p _ _ (mul_ne_zero nb bx) hr (by rwa [padicValRat.mul na ax,va,zero_add])
  rwa [padicValRat.mul nb bx,vb,zero_add] at v
end KummerTwo

/-- Adamchuk follows from the classical diagonal Bernoulli conjecture alone. -/
theorem Adamchuk.from_morishima (h : Adamchuk.Morishima) : type_of% @OMA.S_oeis_a130654.main :=
  Adamchuk.of_morishima KummerTwo.kummer_two h
