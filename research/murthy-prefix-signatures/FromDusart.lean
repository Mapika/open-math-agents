import OMAStatements.S_oeis_a086558
import Mathlib

namespace MurthySignature
open OMA.S_oeis_a086558

theorem decimal_interval {n m : ℕ} (hn : 0<n) (dn : (Nat.digits 10 n).length≤n)
    (lo : n*10^(n-(Nat.digits 10 n).length) ≤ m)
    (hi : m < (n+1)*10^(n-(Nat.digits 10 n).length)) :
    (Nat.digits 10 m).length=n ∧ (Nat.digits 10 n) <:+ (Nat.digits 10 m) := by
  let t := n-(Nat.digits 10 n).length
  let r := m-n*10^t
  change n*10^t ≤ m at lo
  change m < (n+1)*10^t at hi
  have er : r+n*10^t=m := Nat.sub_add_cancel lo
  have small : r<10^t := by rw [Nat.add_mul,one_mul] at hi;omega
  have len := (Nat.digits_length_le_iff (by decide : 1<10) r).mpr small
  have eq:=Nat.digits_append_zeroes_append_digits (b:=10) (m:=n) (n:=r)
    (k:=t-(Nat.digits 10 r).length) (by decide) hn
  rw [Nat.add_sub_of_le len, Nat.mul_comm _ n, er] at eq
  constructor
  · rw [←eq];simp only [List.length_append,List.length_replicate]
    dsimp [t] at *;omega
  · exact ⟨_,eq⟩

theorem sig_mul {u p e : ℕ} (hu : 0<u) (hp : p.Prime) (he : 0<e) (hpu : ¬p∣u) :
    primeSig (u*p^e) = e ::ₘ primeSig u := by
  have hnot : p∉u.primeFactors := fun h=>hpu (Nat.dvd_of_mem_primeFactors h)
  have nz := pow_ne_zero e hp.ne_zero
  have ins : (u*p^e).primeFactors = insert p u.primeFactors := by
    rw [Nat.primeFactors_mul hu.ne' nz,Nat.primeFactors_prime_pow he.ne' hp]
    ext q;simp
  unfold primeSig
  rw [ins,Finset.insert_val_of_notMem hnot,Multiset.map_cons]
  rw [Nat.factorization_mul hu.ne' nz]
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpu,
    Nat.factorization_pow_self hp, zero_add]
  congr 1
  apply Multiset.map_congr rfl
  intro q hq
  have qp : q≠p := by intro heq; subst q;exact hnot hq
  simp [hp.factorization_pow, Finsupp.single_eq_of_ne qp]

theorem length_le (n:ℕ) : (Nat.digits 10 n).length≤n := by
  apply (Nat.digits_length_le_iff (by decide : 1<10) n).mpr
  exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2≤10) _)

theorem exact_power (n:ℕ) (h:2≤n) : ∃ p e u:ℕ,
    p.Prime ∧ 0<e ∧ 0<u ∧ ¬p∣u ∧ n=u*p^e := by
  let p:=n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let e := n.factorization p
  have hn : n≠0 := by omega
  have he : 0<e := hp.factorization_pos_of_dvd hn (Nat.minFac_dvd _)
  have hd : p^e∣n := Nat.ordProj_dvd _ _
  obtain ⟨u,hu⟩:=hd
  have uz : u≠0 := by intro H; simp [H] at hu;omega
  refine ⟨p,e,u,hp,he,Nat.pos_of_ne_zero uz,?_,by simpa [mul_comm] using hu⟩
  intro dvd
  have plus:=Nat.factorization_mul (pow_ne_zero e hp.ne_zero) uz
  have v:=congrArg (fun f:ℕ→₀ℕ=>f p) plus
  rw [←hu] at v
  change e = _ at v
  simp only [Finsupp.add_apply,Nat.factorization_pow_self hp] at v
  have := hp.factorization_pos_of_dvd uz dvd
  omega
end MurthySignature

namespace MurthyPrefix

private theorem quad_two (k : ℕ) (h : 5 ≤ k) : k*(k+1) ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith

private theorem seven_two (k : ℕ) (h : 6 ≤ k) : 7*k ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

private theorem two_ten (k : ℕ) (h : 1 ≤ k) : 2^(k+1) ≤ 10^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ (2:ℕ),pow_succ (10:ℕ)]; omega

theorem cube_two (e : ℕ) : e^3 ≤ 4*2^e := by
  by_cases h : e<5
  · interval_cases e <;> decide
  have he : 5≤e := by omega
  clear h
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e h ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_succ (2:ℕ)]
    nlinarith [Nat.zero_le (i^3),Nat.zero_le (i^2)]

theorem digit_bounds {n e : ℕ} (hn : 32 ≤ n) (he : 0<e) (hpow : 2^e ≤ n) :
    let d := (Nat.digits 10 n).length
    e*d ≤ n-d ∧ 6*e ≤ n-d ∧ d + d ≤ n := by
  let d := (Nat.digits 10 n).length
  change e*d ≤ n-d ∧ 6*e ≤ n-d ∧ d+d ≤ n
  let k := Nat.log 2 n
  have hn0 : n≠0 := by omega
  have hk : 5 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1<(2:ℕ)) hn0).2 hn
  have he' : e ≤ k := (Nat.le_log_iff_pow_le (by decide) hn0).2 hpow
  have lower : 2^k≤n := Nat.pow_log_le_self 2 hn0
  have upper : n<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hd : d ≤ k := by
    have hx := Nat.log_lt_of_lt_pow (b:=10) hn0 (upper.trans_le (two_ten k (by omega)))
    change (Nat.digits 10 n).length ≤ k
    rw [Nat.length_digits _ _ (by decide) hn0]
    omega
  have quad := (quad_two k hk).trans lower
  have hd1 := Nat.mul_le_mul he' hd
  have hd2 := Nat.mul_le_mul_right d (show 1≤e by omega)
  have bounds : e*d+d≤n := by nlinarith
  refine ⟨by omega,?_,by simpa using (show d+d ≤ n by nlinarith)⟩
  by_cases hk5 : k=5
  · rw [hk5] at upper
    norm_num at upper
    have hd2 : d≤2 := by
      change (Nat.digits 10 n).length ≤ 2
      rw [Nat.length_digits _ _ (by decide) hn0]
      have := Nat.log_lt_of_lt_pow (b:=10) (x:=2) hn0 (by norm_num; omega)
      omega
    omega
  · have := (seven_two k (by omega)).trans lower
    omega
end MurthyPrefix

namespace MurthyPrefix

/-- Dusart (2010), Proposition 6.8. -/
def dusart : Prop := ∀ x : ℝ, 396738 ≤ x → ∃ q : ℕ,
  q.Prime ∧ x < q ∧ (q : ℝ) ≤ x*(1+1/(25*(Real.log x)^2))

private theorem relative_power {n e : ℕ} {x q : ℝ}
    (hn : 1 ≤ n) (he : 0 < e) (hx : 0 < x) (hq : 0 < q)
    (hl : (n:ℝ) < e*Real.log x) (hc : e^3 ≤ 4*n)
    (hD : q ≤ x*(1+1/(25*(Real.log x)^2))) :
    (q/x)^e < 1+1/(n:ℝ) := by
  have N : (1:ℝ) ≤ n := by exact_mod_cast hn
  have E : (0:ℝ) < e := by exact_mod_cast he
  have C : (e:ℝ)^3 ≤ 4*n := by exact_mod_cast hc
  have L : 0 < Real.log x := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos E.le h]
  have relative : q/x ≤ 1+1/(25*(Real.log x)^2) := (div_le_iff₀ hx).2 (by linarith)
  have log_bound := Real.log_le_sub_one_of_pos (div_pos hq hx)
  have small : (e:ℝ)*((n:ℝ)+1) < 25*(Real.log x)^2 := by
    have c : (e:ℝ)^3*((n:ℝ)+1) < 25*(n:ℝ)^2 := by
      have h := mul_le_mul_of_nonneg_right C (show (0:ℝ)≤n+1 by positivity)
      nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity) (sub_nonneg.mpr N)]
    have s := mul_self_lt_mul_self (show (0:ℝ)≤n by positivity) hl
    apply (lt_of_mul_lt_mul_right (a := (e:ℝ)^2) ?_ (by positivity))
    nlinarith
  have B : (e:ℝ)*(1/(25*(Real.log x)^2)) < 1/((n:ℝ)+1) := by
    rw [mul_one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact small
  have lb := Real.one_sub_inv_le_log_of_pos (show 0<1+1/(n:ℝ) by positivity)
  have ident : 1-(1+1/(n:ℝ))⁻¹ = 1/((n:ℝ)+1) := by
    field_simp; ring
  rw [ident] at lb
  apply (Real.log_lt_log_iff (pow_pos (div_pos hq hx) _) (by positivity)).1
  rw [Real.log_pow]
  exact (mul_le_mul_of_nonneg_left (by linarith : Real.log (q/x)≤1/(25*(Real.log x)^2)) E.le).trans_lt
    (B.trans_le lb)

theorem large_interval (hd : dusart) {n p e u : ℕ} (hn : 32 ≤ n) (hp : 2 ≤ p)
    (he : 0 < e) (hu : 0 < u) (hfac : n = u*p^e) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧
      n*10^(n-(Nat.digits 10 n).length) < u*q^e ∧
      u*q^e < (n+1)*10^(n-(Nat.digits 10 n).length) := by
  let d := (Nat.digits 10 n).length
  let v := n-d
  let x := (p:ℝ)* (10:ℝ)^((v:ℝ)/e)
  have E : (0:ℝ)<e := by exact_mod_cast he
  have P : (2:ℝ)≤p := by exact_mod_cast hp
  have N : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have U : (0:ℝ)<u := by exact_mod_cast hu
  have p0 : (0:ℝ)<p := by linarith
  have hpow : 2^e ≤ n := by
    calc
      2^e ≤ p^e := Nat.pow_le_pow_left hp _
      _ ≤ u*p^e := Nat.le_mul_of_pos_left _ hu
      _ = n := hfac.symm
  obtain ⟨ed,six,two⟩ := digit_bounds hn he hpow
  change e*d ≤ v at ed
  change 6*e ≤ v at six
  change d+d ≤ n at two
  have vsub : (v:ℝ) = (n:ℝ)-d := Nat.cast_sub (by omega)
  have hv : (0:ℝ) ≤ v := by positivity
  have hve : (6:ℝ)≤(v:ℝ)/e := (le_div_iff₀ E).2 (by exact_mod_cast six)
  have hde : (d:ℝ)≤(v:ℝ)/e := (le_div_iff₀ E).2 (by rw [mul_comm];exact_mod_cast ed)
  have X : 0<x := mul_pos p0 (Real.rpow_pos_of_pos (by norm_num) _)
  have Xlarge : 396738 ≤ x := by
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤10) hve
    norm_num at h
    change 396738 ≤ (p:ℝ)*_
    nlinarith [mul_le_mul_of_nonneg_right P (Real.rpow_nonneg (by norm_num : (0:ℝ)≤10) ((v:ℝ)/e))]
  have nltx : (n:ℝ)<x := by
    have hp10 : n<10^d := Nat.lt_base_pow_length_digits (by decide)
    have hb : (n:ℝ)<(10:ℝ)^d := by exact_mod_cast hp10
    have hh:= Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤10) hde
    rw [Real.rpow_natCast] at hh
    exact hb.trans_le (hh.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have logTen : (2:ℝ)<Real.log 10 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, sq_nonneg (3-Real.exp 1),
      mul_self_lt_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three]
  have hl : (n:ℝ) < e*Real.log x := by
    have tt : (d:ℝ)+d≤n := by exact_mod_cast two
    have vp : (0:ℝ)<v := by nlinarith
    have hlog := Real.log_nonneg (show (1:ℝ)≤p by linarith)
    change _ < (e:ℝ)*Real.log ((p:ℝ)* (10:ℝ)^((v:ℝ)/e))
    rw [Real.log_mul p0.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',Real.log_rpow (by norm_num)]
    have cancel : (e:ℝ)*((v:ℝ)/e*Real.log 10) = v*Real.log 10 := by field_simp
    nlinarith [mul_nonneg E.le hlog,mul_lt_mul_of_pos_left logTen vp]
  have hcube : e^3 ≤ 4*n := (cube_two e).trans (Nat.mul_le_mul_left _ hpow)
  obtain ⟨q,Q,qx,qd⟩ := hd x Xlarge
  have q0 := X.trans qx
  have hratio := relative_power (by omega : 1≤n) he X q0 hl hcube qd
  have scale : (u:ℝ)*x^e = n*(10:ℝ)^v := by
    change (u:ℝ)*((p:ℝ)* (10:ℝ)^((v:ℝ)/e))^e = _
    rw [mul_pow,←Real.rpow_natCast (_ ^ (_:ℝ)) e,←Real.rpow_mul (by norm_num)]
    rw [div_mul_cancel₀ _ E.ne',Real.rpow_natCast]
    rw [←mul_assoc]
    congr 1
    exact_mod_cast hfac.symm
  refine ⟨q,Q,by exact_mod_cast nltx.trans qx,?_,?_⟩
  · have hq := pow_lt_pow_left₀ qx X.le he.ne'
    have := mul_lt_mul_of_pos_left hq U
    rw [scale] at this
    exact_mod_cast this
  · rw [div_pow,div_lt_iff₀ (pow_pos X _)] at hratio
    have hh:=mul_lt_mul_of_pos_left hratio U
    rw [show (u:ℝ)*((1+1/(n:ℝ))*x^e)=(1+1/(n:ℝ))*((u:ℝ)*x^e) by ring,scale] at hh
    have eq : (1+1/(n:ℝ))*((n:ℝ)*(10:ℝ)^v)=(n+1)*(10:ℝ)^v := by field_simp
    rw [eq] at hh
    exact_mod_cast hh
end MurthyPrefix
namespace MurthySignature
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
private def leafPow {n : ℕ} (a : ZMod n) : ℕ → ℕ → ZMod n
  | 0, _ => 1
  | f+1, e =>
    let b := leafPow a f (e/2)
    if e%2=0 then b*b else b*b*a

private theorem leafPow_eq {n : ℕ} (a : ZMod n) (f e : ℕ) (h : e < 2^f) :
    leafPow a f e = a^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, leafPow]
  | succ f ih =>
    rw [leafPow, ih _ (by rw [pow_succ] at h; omega), ←pow_add]
    split <;> rename_i he
    · congr 1
      omega
    · rw [←pow_succ]
      congr 1
      omega

theorem leaf2 : Nat.Prime 2 := by norm_num1
theorem leaf3 : Nat.Prime 3 := by norm_num1
theorem leaf5 : Nat.Prime 5 := by norm_num1
theorem leaf7 : Nat.Prime 7 := by norm_num1
theorem leaf11 : Nat.Prime 11 := by norm_num1
theorem leaf13 : Nat.Prime 13 := by norm_num1
theorem leaf17 : Nat.Prime 17 := by norm_num1
theorem leaf19 : Nat.Prime 19 := by norm_num1
theorem leaf23 : Nat.Prime 23 := by norm_num1
theorem leaf31 : Nat.Prime 31 := by norm_num1
theorem leaf37 : Nat.Prime 37 := by norm_num1
theorem leaf41 : Nat.Prime 41 := by norm_num1
theorem leaf43 : Nat.Prime 43 := by norm_num1
theorem leaf59 : Nat.Prime 59 := by norm_num1
theorem leaf61 : Nat.Prime 61 := by norm_num1
theorem leaf67 : Nat.Prime 67 := by norm_num1
theorem leaf71 : Nat.Prime 71 := by norm_num1
theorem leaf73 : Nat.Prime 73 := by norm_num1
theorem leaf79 : Nat.Prime 79 := by norm_num1
theorem leaf83 : Nat.Prime 83 := by norm_num1
theorem leaf89 : Nat.Prime 89 := by norm_num1
theorem leaf97 : Nat.Prime 97 := by norm_num1
theorem leaf101 : Nat.Prime 101 := by norm_num1
theorem leaf103 : Nat.Prime 103 := by norm_num1
theorem leaf107 : Nat.Prime 107 := by norm_num1
theorem leaf109 : Nat.Prime 109 := by norm_num1
theorem leaf127 : Nat.Prime 127 := by norm_num1
theorem leaf131 : Nat.Prime 131 := by norm_num1
theorem leaf137 : Nat.Prime 137 := by norm_num1
theorem leaf151 : Nat.Prime 151 := by norm_num1
theorem leaf157 : Nat.Prime 157 := by norm_num1
theorem leaf173 : Nat.Prime 173 := by norm_num1
theorem leaf193 : Nat.Prime 193 := by norm_num1
theorem leaf199 : Nat.Prime 199 := by norm_num1
theorem leaf233 : Nat.Prime 233 := by norm_num1
theorem leaf257 : Nat.Prime 257 := by norm_num1
theorem leaf277 : Nat.Prime 277 := by norm_num1
theorem leaf293 : Nat.Prime 293 := by norm_num1
theorem leaf307 : Nat.Prime 307 := by norm_num1
theorem leaf353 : Nat.Prime 353 := by norm_num1
theorem leaf379 : Nat.Prime 379 := by norm_num1
theorem leaf401 : Nat.Prime 401 := by norm_num1
theorem leaf419 : Nat.Prime 419 := by norm_num1
theorem leaf431 : Nat.Prime 431 := by norm_num1
theorem leaf449 : Nat.Prime 449 := by norm_num1
theorem leaf593 : Nat.Prime 593 := by norm_num1
theorem leaf641 : Nat.Prime 641 := by norm_num1
theorem leaf661 : Nat.Prime 661 := by norm_num1
theorem leaf739 : Nat.Prime 739 := by norm_num1
theorem leaf827 : Nat.Prime 827 := by norm_num1
theorem leaf953 : Nat.Prime 953 := by norm_num1
theorem leaf1039 : Nat.Prime 1039 := by norm_num1
theorem leaf1201 : Nat.Prime 1201 := by norm_num1
theorem leaf1409 : Nat.Prime 1409 := by norm_num1
theorem leaf1823 : Nat.Prime 1823 := by norm_num1
theorem leaf2423 : Nat.Prime 2423 := by norm_num1
theorem leaf2477 : Nat.Prime 2477 := by norm_num1
theorem leaf2731 : Nat.Prime 2731 := by norm_num1
theorem leaf2957 : Nat.Prime 2957 := by norm_num1
theorem leaf3001 : Nat.Prime 3001 := by norm_num1
theorem leaf3301 : Nat.Prime 3301 := by norm_num1
theorem leaf3329 : Nat.Prime 3329 := by norm_num1
theorem leaf4027 : Nat.Prime 4027 := by norm_num1
theorem leaf4129 : Nat.Prime 4129 := by norm_num1
theorem leaf4931 : Nat.Prime 4931 := by norm_num1
theorem leaf5381 : Nat.Prime 5381 := by norm_num1
theorem leaf6329 : Nat.Prime 6329 := by norm_num1
theorem leaf9091 : Nat.Prime 9091 := by norm_num1
theorem leaf9337 : Nat.Prime 9337 := by norm_num1
theorem leaf10859 : Nat.Prime 10859 := by
  apply lucas_primality 10859 (2 : ZMod 10859)
  · rw [←leafPow_eq _ 14 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 10859 - 1 = (2 * 61 * 89 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf61, Nat.dvd_prime leaf89, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 14 _ (by decide)] <;> decide +kernel
theorem leaf11437 : Nat.Prime 11437 := by
  apply lucas_primality 11437 (2 : ZMod 11437)
  · rw [←leafPow_eq _ 14 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 11437 - 1 = (2 * 2 * 3 * 953 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf953, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 14 _ (by decide)] <;> decide +kernel
theorem leaf13049 : Nat.Prime 13049 := by
  apply lucas_primality 13049 (3 : ZMod 13049)
  · rw [←leafPow_eq _ 14 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 13049 - 1 = (2 * 2 * 2 * 7 * 233 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf7, Nat.dvd_prime leaf233, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 14 _ (by decide)] <;> decide +kernel
theorem leaf19813 : Nat.Prime 19813 := by
  apply lucas_primality 19813 (2 : ZMod 19813)
  · rw [←leafPow_eq _ 15 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 19813 - 1 = (2 * 2 * 3 * 13 * 127 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf13, Nat.dvd_prime leaf127, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 15 _ (by decide)] <;> decide +kernel
theorem leaf24061 : Nat.Prime 24061 := by
  apply lucas_primality 24061 (10 : ZMod 24061)
  · rw [←leafPow_eq _ 15 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 24061 - 1 = (2 * 2 * 3 * 5 * 401 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf401, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 15 _ (by decide)] <;> decide +kernel
theorem leaf26633 : Nat.Prime 26633 := by
  apply lucas_primality 26633 (3 : ZMod 26633)
  · rw [←leafPow_eq _ 15 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 26633 - 1 = (2 * 2 * 2 * 3329 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3329, hq.ne_one, false_or, or_self] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 15 _ (by decide)] <;> decide +kernel
theorem leaf27337 : Nat.Prime 27337 := by
  apply lucas_primality 27337 (5 : ZMod 27337)
  · rw [←leafPow_eq _ 15 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 27337 - 1 = (2 * 2 * 2 * 3 * 17 * 67 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf17, Nat.dvd_prime leaf67, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 15 _ (by decide)] <;> decide +kernel
theorem leaf30011 : Nat.Prime 30011 := by
  apply lucas_primality 30011 (2 : ZMod 30011)
  · rw [←leafPow_eq _ 15 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 30011 - 1 = (2 * 5 * 3001 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf3001, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 15 _ (by decide)] <;> decide +kernel
theorem leaf50021 : Nat.Prime 50021 := by
  apply lucas_primality 50021 (2 : ZMod 50021)
  · rw [←leafPow_eq _ 16 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 50021 - 1 = (2 * 2 * 5 * 41 * 61 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf41, Nat.dvd_prime leaf61, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 16 _ (by decide)] <;> decide +kernel
theorem leaf64433 : Nat.Prime 64433 := by
  apply lucas_primality 64433 (3 : ZMod 64433)
  · rw [←leafPow_eq _ 16 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 64433 - 1 = (2 * 2 * 2 * 2 * 4027 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf4027, hq.ne_one, false_or, or_self] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 16 _ (by decide)] <;> decide +kernel
theorem leaf69857 : Nat.Prime 69857 := by
  apply lucas_primality 69857 (3 : ZMod 69857)
  · rw [←leafPow_eq _ 17 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 69857 - 1 = (2 * 2 * 2 * 2 * 2 * 37 * 59 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf37, Nat.dvd_prime leaf59, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 17 _ (by decide)] <;> decide +kernel
theorem leaf72073 : Nat.Prime 72073 := by
  apply lucas_primality 72073 (5 : ZMod 72073)
  · rw [←leafPow_eq _ 17 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 72073 - 1 = (2 * 2 * 2 * 3 * 3 * 7 * 11 * 13 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7, Nat.dvd_prime leaf11, Nat.dvd_prime leaf13, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 17 _ (by decide)] <;> decide +kernel
theorem leaf106453 : Nat.Prime 106453 := by
  apply lucas_primality 106453 (6 : ZMod 106453)
  · rw [←leafPow_eq _ 17 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 106453 - 1 = (2 * 2 * 3 * 3 * 2957 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf2957, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 17 _ (by decide)] <;> decide +kernel
theorem leaf115613 : Nat.Prime 115613 := by
  apply lucas_primality 115613 (2 : ZMod 115613)
  · rw [←leafPow_eq _ 17 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 115613 - 1 = (2 * 2 * 7 * 4129 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf7, Nat.dvd_prime leaf4129, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 17 _ (by decide)] <;> decide +kernel
theorem leaf158449 : Nat.Prime 158449 := by
  apply lucas_primality 158449 (19 : ZMod 158449)
  · rw [←leafPow_eq _ 18 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 158449 - 1 = (2 * 2 * 2 * 2 * 3 * 3301 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf3301, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 18 _ (by decide)] <;> decide +kernel
theorem leaf200003 : Nat.Prime 200003 := by
  apply lucas_primality 200003 (2 : ZMod 200003)
  · rw [←leafPow_eq _ 18 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 200003 - 1 = (2 * 11 * 9091 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf11, Nat.dvd_prime leaf9091, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 18 _ (by decide)] <;> decide +kernel
theorem leaf347489 : Nat.Prime 347489 := by
  apply lucas_primality 347489 (3 : ZMod 347489)
  · rw [←leafPow_eq _ 19 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 347489 - 1 = (2 * 2 * 2 * 2 * 2 * 10859 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf10859, hq.ne_one, false_or, or_self] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 19 _ (by decide)] <;> decide +kernel
theorem leaf622669 : Nat.Prime 622669 := by
  apply lucas_primality 622669 (2 : ZMod 622669)
  · rw [←leafPow_eq _ 20 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 622669 - 1 = (2 * 2 * 3 * 19 * 2731 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf19, Nat.dvd_prime leaf2731, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 20 _ (by decide)] <;> decide +kernel
theorem leaf633797 : Nat.Prime 633797 := by
  apply lucas_primality 633797 (2 : ZMod 633797)
  · rw [←leafPow_eq _ 20 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 633797 - 1 = (2 * 2 * 158449 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf158449, hq.ne_one, false_or, or_self] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 20 _ (by decide)] <;> decide +kernel
theorem leaf694979 : Nat.Prime 694979 := by
  apply lucas_primality 694979 (2 : ZMod 694979)
  · rw [←leafPow_eq _ 20 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 694979 - 1 = (2 * 347489 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf347489, hq.ne_one, false_or] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 20 _ (by decide)] <;> decide +kernel
theorem leaf800281 : Nat.Prime 800281 := by
  apply lucas_primality 800281 (21 : ZMod 800281)
  · rw [←leafPow_eq _ 20 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 800281 - 1 = (2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 * 13 * 19 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf13, Nat.dvd_prime leaf19, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 20 _ (by decide)] <;> decide +kernel
theorem leaf1312177 : Nat.Prime 1312177 := by
  apply lucas_primality 1312177 (5 : ZMod 1312177)
  · rw [←leafPow_eq _ 21 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 1312177 - 1 = (2 * 2 * 2 * 2 * 3 * 27337 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf27337, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 21 _ (by decide)] <;> decide +kernel
theorem leaf2113511 : Nat.Prime 2113511 := by
  apply lucas_primality 2113511 (7 : ZMod 2113511)
  · rw [←leafPow_eq _ 22 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 2113511 - 1 = (2 * 5 * 7 * 109 * 277 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf7, Nat.dvd_prime leaf109, Nat.dvd_prime leaf277, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 22 _ (by decide)] <;> decide +kernel
theorem leaf2184859 : Nat.Prime 2184859 := by
  apply lucas_primality 2184859 (2 : ZMod 2184859)
  · rw [←leafPow_eq _ 22 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 2184859 - 1 = (2 * 3 * 3 * 13 * 9337 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf13, Nat.dvd_prime leaf9337, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 22 _ (by decide)] <;> decide +kernel
theorem leaf3260591 : Nat.Prime 3260591 := by
  apply lucas_primality 3260591 (11 : ZMod 3260591)
  · rw [←leafPow_eq _ 22 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 3260591 - 1 = (2 * 5 * 19 * 131 * 131 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf19, Nat.dvd_prime leaf131, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 22 _ (by decide)] <;> decide +kernel
theorem leaf4227023 : Nat.Prime 4227023 := by
  apply lucas_primality 4227023 (5 : ZMod 4227023)
  · rw [←leafPow_eq _ 23 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 4227023 - 1 = (2 * 2113511 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf2113511, hq.ne_one, false_or] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 23 _ (by decide)] <;> decide +kernel
theorem leaf5882353 : Nat.Prime 5882353 := by
  apply lucas_primality 5882353 (15 : ZMod 5882353)
  · rw [←leafPow_eq _ 23 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 5882353 - 1 = (2 * 2 * 2 * 2 * 3 * 7 * 7 * 41 * 61 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7, Nat.dvd_prime leaf41, Nat.dvd_prime leaf61, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 23 _ (by decide)] <;> decide +kernel
theorem leaf6023153 : Nat.Prime 6023153 := by
  apply lucas_primality 6023153 (3 : ZMod 6023153)
  · rw [←leafPow_eq _ 23 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 6023153 - 1 = (2 * 2 * 2 * 2 * 19 * 19813 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf19, Nat.dvd_prime leaf19813, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 23 _ (by decide)] <;> decide +kernel
theorem leaf7000003 : Nat.Prime 7000003 := by
  apply lucas_primality 7000003 (2 : ZMod 7000003)
  · rw [←leafPow_eq _ 23 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 7000003 - 1 = (2 * 3 * 3 * 157 * 2477 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf157, Nat.dvd_prime leaf2477, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 23 _ (by decide)] <;> decide +kernel
theorem leaf7524707 : Nat.Prime 7524707 := by
  apply lucas_primality 7524707 (2 : ZMod 7524707)
  · rw [←leafPow_eq _ 23 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 7524707 - 1 = (2 * 7 * 109 * 4931 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf7, Nat.dvd_prime leaf109, Nat.dvd_prime leaf4931, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 23 _ (by decide)] <;> decide +kernel
theorem leaf43088699 : Nat.Prime 43088699 := by
  apply lucas_primality 43088699 (2 : ZMod 43088699)
  · rw [←leafPow_eq _ 26 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 43088699 - 1 = (2 * 31 * 694979 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf31, Nat.dvd_prime leaf694979, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 26 _ (by decide)] <;> decide +kernel
theorem leaf45403639 : Nat.Prime 45403639 := by
  apply lucas_primality 45403639 (6 : ZMod 45403639)
  · rw [←leafPow_eq _ 26 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 45403639 - 1 = (2 * 3 * 7 * 593 * 1823 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7, Nat.dvd_prime leaf593, Nat.dvd_prime leaf1823, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 26 _ (by decide)] <;> decide +kernel
theorem leaf46181623 : Nat.Prime 46181623 := by
  apply lucas_primality 46181623 (3 : ZMod 46181623)
  · rw [←leafPow_eq _ 26 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 46181623 - 1 = (2 * 3 * 17 * 17 * 26633 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf17, Nat.dvd_prime leaf26633, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 26 _ (by decide)] <;> decide +kernel
theorem leaf66666667 : Nat.Prime 66666667 := by
  apply lucas_primality 66666667 (3 : ZMod 66666667)
  · rw [←leafPow_eq _ 26 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 66666667 - 1 = (2 * 3 * 11 * 73 * 101 * 137 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf11, Nat.dvd_prime leaf73, Nat.dvd_prime leaf101, Nat.dvd_prime leaf137, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 26 _ (by decide)] <;> decide +kernel
theorem leaf99990001 : Nat.Prime 99990001 := by
  apply lucas_primality 99990001 (13 : ZMod 99990001)
  · rw [←leafPow_eq _ 27 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 99990001 - 1 = (2 * 2 * 2 * 2 * 3 * 3 * 5 * 5 * 5 * 5 * 11 * 101 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf11, Nat.dvd_prime leaf101, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 27 _ (by decide)] <;> decide +kernel
theorem leaf177676801 : Nat.Prime 177676801 := by
  apply lucas_primality 177676801 (23 : ZMod 177676801)
  · rw [←leafPow_eq _ 28 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 177676801 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 5 * 5 * 7 * 661 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf7, Nat.dvd_prime leaf661, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 28 _ (by decide)] <;> decide +kernel
theorem leaf200000033 : Nat.Prime 200000033 := by
  apply lucas_primality 200000033 (3 : ZMod 200000033)
  · rw [←leafPow_eq _ 28 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 200000033 - 1 = (2 * 2 * 2 * 2 * 2 * 97 * 64433 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf97, Nat.dvd_prime leaf64433, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 28 _ (by decide)] <;> decide +kernel
theorem leaf201450463 : Nat.Prime 201450463 := by
  apply lucas_primality 201450463 (3 : ZMod 201450463)
  · rw [←leafPow_eq _ 28 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 201450463 - 1 = (2 * 3 * 31 * 83 * 13049 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf31, Nat.dvd_prime leaf83, Nat.dvd_prime leaf13049, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 28 _ (by decide)] <;> decide +kernel
theorem leaf503875969 : Nat.Prime 503875969 := by
  apply lucas_primality 503875969 (23 : ZMod 503875969)
  · rw [←leafPow_eq _ 29 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 503875969 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 1312177 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf1312177, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 29 _ (by decide)] <;> decide +kernel
theorem leaf550000001 : Nat.Prime 550000001 := by
  apply lucas_primality 550000001 (7 : ZMod 550000001)
  · rw [←leafPow_eq _ 30 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 550000001 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 5 * 5 * 5 * 5 * 5 * 5 * 5 * 5 * 11 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf11, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 30 _ (by decide)] <;> decide +kernel
theorem leaf642507497 : Nat.Prime 642507497 := by
  apply lucas_primality 642507497 (3 : ZMod 642507497)
  · rw [←leafPow_eq _ 30 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 642507497 - 1 = (2 * 2 * 2 * 19 * 4227023 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf19, Nat.dvd_prime leaf4227023, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 30 _ (by decide)] <;> decide +kernel
theorem leaf646330423 : Nat.Prime 646330423 := by
  apply lucas_primality 646330423 (3 : ZMod 646330423)
  · rw [←leafPow_eq _ 30 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 646330423 - 1 = (2 * 3 * 173 * 622669 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf173, Nat.dvd_prime leaf622669, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 30 _ (by decide)] <;> decide +kernel
theorem leaf1822410991 : Nat.Prime 1822410991 := by
  apply lucas_primality 1822410991 (3 : ZMod 1822410991)
  · rw [←leafPow_eq _ 31 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 1822410991 - 1 = (2 * 3 * 3 * 5 * 61 * 137 * 2423 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf61, Nat.dvd_prime leaf137, Nat.dvd_prime leaf2423, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 31 _ (by decide)] <;> decide +kernel
theorem leaf2000000011 : Nat.Prime 2000000011 := by
  apply lucas_primality 2000000011 (2 : ZMod 2000000011)
  · rw [←leafPow_eq _ 31 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 2000000011 - 1 = (2 * 3 * 5 * 66666667 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf66666667, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 31 _ (by decide)] <;> decide +kernel
theorem leaf2547279793 : Nat.Prime 2547279793 := by
  apply lucas_primality 2547279793 (5 : ZMod 2547279793)
  · rw [←leafPow_eq _ 32 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 2547279793 - 1 = (2 * 2 * 2 * 2 * 3 * 3 * 3 * 79 * 101 * 739 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf79, Nat.dvd_prime leaf101, Nat.dvd_prime leaf739, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 32 _ (by decide)] <;> decide +kernel
theorem leaf6817384543 : Nat.Prime 6817384543 := by
  apply lucas_primality 6817384543 (3 : ZMod 6817384543)
  · rw [←leafPow_eq _ 33 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 6817384543 - 1 = (2 * 3 * 151 * 7524707 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf151, Nat.dvd_prime leaf7524707, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 33 _ (by decide)] <;> decide +kernel
theorem leaf10245462533 : Nat.Prime 10245462533 := by
  apply lucas_primality 10245462533 (2 : ZMod 10245462533)
  · rw [←leafPow_eq _ 34 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 10245462533 - 1 = (2 * 2 * 24061 * 106453 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf24061, Nat.dvd_prime leaf106453, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 34 _ (by decide)] <;> decide +kernel
theorem leaf11000000021 : Nat.Prime 11000000021 := by
  apply lucas_primality 11000000021 (2 : ZMod 11000000021)
  · rw [←leafPow_eq _ 34 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 11000000021 - 1 = (2 * 2 * 5 * 550000001 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf550000001, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 34 _ (by decide)] <;> decide +kernel
theorem leaf13788887533 : Nat.Prime 13788887533 := by
  apply lucas_primality 13788887533 (5 : ZMod 13788887533)
  · rw [←leafPow_eq _ 34 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 13788887533 - 1 = (2 * 2 * 3 * 7 * 7 * 37 * 633797 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7, Nat.dvd_prime leaf37, Nat.dvd_prime leaf633797, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 34 _ (by decide)] <;> decide +kernel
theorem leaf44776119403 : Nat.Prime 44776119403 := by
  apply lucas_primality 44776119403 (5 : ZMod 44776119403)
  · rw [←leafPow_eq _ 36 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 44776119403 - 1 = (2 * 3 * 3 * 7 * 59 * 6023153 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7, Nat.dvd_prime leaf59, Nat.dvd_prime leaf6023153, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 36 _ (by decide)] <;> decide +kernel
theorem leaf49038797077 : Nat.Prime 49038797077 := by
  apply lucas_primality 49038797077 (2 : ZMod 49038797077)
  · rw [←leafPow_eq _ 36 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 49038797077 - 1 = (2 * 2 * 3 * 23 * 177676801 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf23, Nat.dvd_prime leaf177676801, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 36 _ (by decide)] <;> decide +kernel
theorem leaf790569415043 : Nat.Prime 790569415043 := by
  apply lucas_primality 790569415043 (2 : ZMod 790569415043)
  · rw [←leafPow_eq _ 40 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 790569415043 - 1 = (2 * 11 * 103 * 107 * 3260591 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf11, Nat.dvd_prime leaf103, Nat.dvd_prime leaf107, Nat.dvd_prime leaf3260591, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 40 _ (by decide)] <;> decide +kernel
theorem leaf1300000000021 : Nat.Prime 1300000000021 := by
  apply lucas_primality 1300000000021 (13 : ZMod 1300000000021)
  · rw [←leafPow_eq _ 41 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 1300000000021 - 1 = (2 * 2 * 3 * 5 * 43 * 503875969 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf43, Nat.dvd_prime leaf503875969, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 41 _ (by decide)] <;> decide +kernel
theorem leaf1581138830087 : Nat.Prime 1581138830087 := by
  apply lucas_primality 1581138830087 (5 : ZMod 1581138830087)
  · rw [←leafPow_eq _ 41 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 1581138830087 - 1 = (2 * 790569415043 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf790569415043, hq.ne_one, false_or] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 41 _ (by decide)] <;> decide +kernel
theorem leaf2000000000003 : Nat.Prime 2000000000003 := by
  apply lucas_primality 2000000000003 (2 : ZMod 2000000000003)
  · rw [←leafPow_eq _ 41 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 2000000000003 - 1 = (2 * 73 * 137 * 99990001 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf73, Nat.dvd_prime leaf137, Nat.dvd_prime leaf99990001, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 41 _ (by decide)] <;> decide +kernel
theorem leaf7087795205191 : Nat.Prime 7087795205191 := by
  apply lucas_primality 7087795205191 (7 : ZMod 7087795205191)
  · rw [←leafPow_eq _ 43 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 7087795205191 - 1 = (2 * 3 * 5 * 7 * 257 * 379 * 419 * 827 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf7, Nat.dvd_prime leaf257, Nat.dvd_prime leaf379, Nat.dvd_prime leaf419, Nat.dvd_prime leaf827, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 43 _ (by decide)] <;> decide +kernel
theorem leaf10678391959799 : Nat.Prime 10678391959799 := by
  apply lucas_primality 10678391959799 (7 : ZMod 10678391959799)
  · rw [←leafPow_eq _ 44 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 10678391959799 - 1 = (2 * 115613 * 46181623 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf115613, Nat.dvd_prime leaf46181623, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 44 _ (by decide)] <;> decide +kernel
theorem leaf20000000000021 : Nat.Prime 20000000000021 := by
  apply lucas_primality 20000000000021 (2 : ZMod 20000000000021)
  · rw [←leafPow_eq _ 45 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 20000000000021 - 1 = (2 * 2 * 5 * 73 * 137 * 99990001 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf73, Nat.dvd_prime leaf137, Nat.dvd_prime leaf99990001, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 45 _ (by decide)] <;> decide +kernel
theorem leaf30000000000011 : Nat.Prime 30000000000011 := by
  apply lucas_primality 30000000000011 (10 : ZMod 30000000000011)
  · rw [←leafPow_eq _ 45 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 30000000000011 - 1 = (2 * 5 * 67 * 44776119403 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf67, Nat.dvd_prime leaf44776119403, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 45 _ (by decide)] <;> decide +kernel
theorem leaf85053542462293 : Nat.Prime 85053542462293 := by
  apply lucas_primality 85053542462293 (5 : ZMod 85053542462293)
  · rw [←leafPow_eq _ 47 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 85053542462293 - 1 = (2 * 2 * 3 * 7087795205191 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7087795205191, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 47 _ (by decide)] <;> decide +kernel
theorem leaf145342678490237 : Nat.Prime 145342678490237 := by
  apply lucas_primality 145342678490237 (2 : ZMod 145342678490237)
  · rw [←leafPow_eq _ 48 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 145342678490237 - 1 = (2 * 2 * 800281 * 45403639 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf800281, Nat.dvd_prime leaf45403639, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 48 _ (by decide)] <;> decide +kernel
theorem leaf340214169849173 : Nat.Prime 340214169849173 := by
  apply lucas_primality 340214169849173 (2 : ZMod 340214169849173)
  · rw [←leafPow_eq _ 49 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 340214169849173 - 1 = (2 * 2 * 85053542462293 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf85053542462293, hq.ne_one, false_or, or_self] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 49 _ (by decide)] <;> decide +kernel
theorem leaf9999999900000001 : Nat.Prime 9999999900000001 := by
  apply lucas_primality 9999999900000001 (7 : ZMod 9999999900000001)
  · rw [←leafPow_eq _ 54 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 9999999900000001 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 5 * 5 * 5 * 5 * 5 * 5 * 5 * 5 * 11 * 73 * 101 * 137 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf11, Nat.dvd_prime leaf73, Nat.dvd_prime leaf101, Nat.dvd_prime leaf137, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 54 _ (by decide)] <;> decide +kernel
theorem leaf17000000000000009 : Nat.Prime 17000000000000009 := by
  apply lucas_primality 17000000000000009 (3 : ZMod 17000000000000009)
  · rw [←leafPow_eq _ 54 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 17000000000000009 - 1 = (2 * 2 * 2 * 199 * 10678391959799 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf199, Nat.dvd_prime leaf10678391959799, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 54 _ (by decide)] <;> decide +kernel
theorem leaf20000000000000003 : Nat.Prime 20000000000000003 := by
  apply lucas_primality 20000000000000003 (2 : ZMod 20000000000000003)
  · rw [←leafPow_eq _ 55 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 20000000000000003 - 1 = (2 * 353 * 449 * 641 * 1409 * 69857 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf353, Nat.dvd_prime leaf449, Nat.dvd_prime leaf641, Nat.dvd_prime leaf1409, Nat.dvd_prime leaf69857, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 55 _ (by decide)] <;> decide +kernel
theorem leaf234552687831667897 : Nat.Prime 234552687831667897 := by
  apply lucas_primality 234552687831667897 (5 : ZMod 234552687831667897)
  · rw [←leafPow_eq _ 58 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 234552687831667897 - 1 = (2 * 2 * 2 * 3 * 23 * 31 * 5381 * 2547279793 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf23, Nat.dvd_prime leaf31, Nat.dvd_prime leaf5381, Nat.dvd_prime leaf2547279793, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 58 _ (by decide)] <;> decide +kernel
theorem leaf378880611391237201 : Nat.Prime 378880611391237201 := by
  apply lucas_primality 378880611391237201 (17 : ZMod 378880611391237201)
  · rw [←leafPow_eq _ 59 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 378880611391237201 - 1 = (2 * 2 * 2 * 2 * 3 * 5 * 5 * 7 * 71 * 193 * 277 * 1039 * 11437 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf7, Nat.dvd_prime leaf71, Nat.dvd_prime leaf193, Nat.dvd_prime leaf277, Nat.dvd_prime leaf1039, Nat.dvd_prime leaf11437, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 59 _ (by decide)] <;> decide +kernel
theorem leaf1900000000000000009 : Nat.Prime 1900000000000000009 := by
  apply lucas_primality 1900000000000000009 (7 : ZMod 1900000000000000009)
  · rw [←leafPow_eq _ 61 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 1900000000000000009 - 1 = (2 * 2 * 2 * 3 * 3 * 11 * 293 * 1201 * 6817384543 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf11, Nat.dvd_prime leaf293, Nat.dvd_prime leaf1201, Nat.dvd_prime leaf6817384543, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 61 _ (by decide)] <;> decide +kernel
theorem leaf30000000000000000041 : Nat.Prime 30000000000000000041 := by
  apply lucas_primality 30000000000000000041 (3 : ZMod 30000000000000000041)
  · rw [←leafPow_eq _ 65 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 30000000000000000041 - 1 = (2 * 2 * 2 * 5 * 7 * 2184859 * 49038797077 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf5, Nat.dvd_prime leaf7, Nat.dvd_prime leaf2184859, Nat.dvd_prime leaf49038797077, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 65 _ (by decide)] <;> decide +kernel
theorem leaf200000000000000000089 : Nat.Prime 200000000000000000089 := by
  apply lucas_primality 200000000000000000089 (34 : ZMod 200000000000000000089)
  · rw [←leafPow_eq _ 68 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 200000000000000000089 - 1 = (2 * 2 * 2 * 3 * 3 * 201450463 * 13788887533 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf201450463, Nat.dvd_prime leaf13788887533, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 68 _ (by decide)] <;> decide +kernel
theorem leaf23000000000000000000003 : Nat.Prime 23000000000000000000003 := by
  apply lucas_primality 23000000000000000000003 (2 : ZMod 23000000000000000000003)
  · rw [←leafPow_eq _ 75 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 23000000000000000000003 - 1 = (2 * 7 * 67 * 72073 * 340214169849173 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf7, Nat.dvd_prime leaf67, Nat.dvd_prime leaf72073, Nat.dvd_prime leaf340214169849173, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 75 _ (by decide)] <;> decide +kernel
theorem leaf2000000000000000000000003 : Nat.Prime 2000000000000000000000003 := by
  apply lucas_primality 2000000000000000000000003 (2 : ZMod 2000000000000000000000003)
  · rw [←leafPow_eq _ 81 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 2000000000000000000000003 - 1 = (2 * 17 * 5882353 * 9999999900000001 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf17, Nat.dvd_prime leaf5882353, Nat.dvd_prime leaf9999999900000001, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 81 _ (by decide)] <;> decide +kernel
theorem leaf20000000000000000000000000131 : Nat.Prime 20000000000000000000000000131 := by
  apply lucas_primality 20000000000000000000000000131 (2 : ZMod 20000000000000000000000000131)
  · rw [←leafPow_eq _ 95 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 20000000000000000000000000131 - 1 = (2 * 3 * 5 * 11 * 11 * 59 * 642507497 * 145342678490237 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf11, Nat.dvd_prime leaf59, Nat.dvd_prime leaf642507497, Nat.dvd_prime leaf145342678490237, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 95 _ (by decide)] <;> decide +kernel
theorem leaf29000000000000000000000000023 : Nat.Prime 29000000000000000000000000023 := by
  apply lucas_primality 29000000000000000000000000023 (3 : ZMod 29000000000000000000000000023)
  · rw [←leafPow_eq _ 95 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 29000000000000000000000000023 - 1 = (2 * 3 * 7 * 1822410991 * 378880611391237201 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7, Nat.dvd_prime leaf1822410991, Nat.dvd_prime leaf378880611391237201, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 95 _ (by decide)] <;> decide +kernel
theorem leaf3100000000000000000000000000291 : Nat.Prime 3100000000000000000000000000291 := by
  apply lucas_primality 3100000000000000000000000000291 (3 : ZMod 3100000000000000000000000000291)
  · rw [←leafPow_eq _ 102 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 3100000000000000000000000000291 - 1 = (2 * 3 * 5 * 43 * 10245462533 * 234552687831667897 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf43, Nat.dvd_prime leaf10245462533, Nat.dvd_prime leaf234552687831667897, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 102 _ (by decide)] <;> decide +kernel
end MurthySignature
namespace MurthySignature
open OMA.S_oeis_a086558

theorem witness {n p e q u : ℕ} (hn : 0<n) (hp : p.Prime) (he : 0<e) (hq : q.Prime)
    (hu : 0<u) (hpu : ¬p∣u) (hqu : ¬q∣u) (hfac : n=u*p^e)
    (lo : n*10^(n-(Nat.digits 10 n).length) ≤ u*q^e)
    (hi : u*q^e < (n+1)*10^(n-(Nat.digits 10 n).length)) :
    ∃ m : ℕ, (Nat.digits 10 m).length=n ∧
        (Nat.digits 10 n) <:+ (Nat.digits 10 m) ∧ primeSig m=primeSig n := by
  obtain ⟨l,h⟩ := decimal_interval hn (length_le n) lo hi
  exact ⟨_,l,h,by rw [hfac,sig_mul hu hq he hqu,sig_mul hu hp he hpu]⟩

theorem small (n : ℕ) (hn : 0<n) (h : n<32) :
    ∃ m : ℕ, (Nat.digits 10 m).length=n ∧
        (Nat.digits 10 n) <:+ (Nat.digits 10 m) ∧ primeSig m=primeSig n := by
  interval_cases n
  · exact ⟨1,by decide,⟨[],rfl⟩,rfl⟩
  · apply witness (p:=2) (e:=1) (q:=23) (u:=1) (by decide) (by norm_num1) (by decide) leaf23 <;> decide +kernel
  · apply witness (p:=3) (e:=1) (q:=307) (u:=1) (by decide) (by norm_num1) (by decide) leaf307 <;> decide +kernel
  · apply witness (p:=2) (e:=2) (q:=67) (u:=1) (by decide) (by norm_num1) (by decide) leaf67 <;> decide +kernel
  · apply witness (p:=5) (e:=1) (q:=50021) (u:=1) (by decide) (by norm_num1) (by decide) leaf50021 <;> decide +kernel
  · apply witness (p:=2) (e:=1) (q:=200003) (u:=3) (by decide) (by norm_num1) (by decide) leaf200003 <;> decide +kernel
  · apply witness (p:=7) (e:=1) (q:=7000003) (u:=1) (by decide) (by norm_num1) (by decide) leaf7000003 <;> decide +kernel
  · apply witness (p:=2) (e:=3) (q:=431) (u:=1) (by decide) (by norm_num1) (by decide) leaf431 <;> decide +kernel
  · apply witness (p:=3) (e:=2) (q:=30011) (u:=1) (by decide) (by norm_num1) (by decide) leaf30011 <;> decide +kernel
  · apply witness (p:=2) (e:=1) (q:=200000033) (u:=5) (by decide) (by norm_num1) (by decide) leaf200000033 <;> decide +kernel
  · apply witness (p:=11) (e:=1) (q:=11000000021) (u:=1) (by decide) (by norm_num1) (by decide) leaf11000000021 <;> decide +kernel
  · apply witness (p:=2) (e:=2) (q:=200003) (u:=3) (by decide) (by norm_num1) (by decide) leaf200003 <;> decide +kernel
  · apply witness (p:=13) (e:=1) (q:=1300000000021) (u:=1) (by decide) (by norm_num1) (by decide) leaf1300000000021 <;> decide +kernel
  · apply witness (p:=2) (e:=1) (q:=2000000000003) (u:=7) (by decide) (by norm_num1) (by decide) leaf2000000000003 <;> decide +kernel
  · apply witness (p:=3) (e:=1) (q:=30000000000011) (u:=5) (by decide) (by norm_num1) (by decide) leaf30000000000011 <;> decide +kernel
  · apply witness (p:=2) (e:=4) (q:=6329) (u:=1) (by decide) (by norm_num1) (by decide) leaf6329 <;> decide +kernel
  · apply witness (p:=17) (e:=1) (q:=17000000000000009) (u:=1) (by decide) (by norm_num1) (by decide) leaf17000000000000009 <;> decide +kernel
  · apply witness (p:=2) (e:=1) (q:=20000000000000003) (u:=9) (by decide) (by norm_num1) (by decide) leaf20000000000000003 <;> decide +kernel
  · apply witness (p:=19) (e:=1) (q:=1900000000000000009) (u:=1) (by decide) (by norm_num1) (by decide) leaf1900000000000000009 <;> decide +kernel
  · apply witness (p:=2) (e:=2) (q:=2000000011) (u:=5) (by decide) (by norm_num1) (by decide) leaf2000000011 <;> decide +kernel
  · apply witness (p:=3) (e:=1) (q:=30000000000000000041) (u:=7) (by decide) (by norm_num1) (by decide) leaf30000000000000000041 <;> decide +kernel
  · apply witness (p:=2) (e:=1) (q:=200000000000000000089) (u:=11) (by decide) (by norm_num1) (by decide) leaf200000000000000000089 <;> decide +kernel
  · apply witness (p:=23) (e:=1) (q:=23000000000000000000003) (u:=1) (by decide) (by norm_num1) (by decide) leaf23000000000000000000003 <;> decide +kernel
  · apply witness (p:=2) (e:=3) (q:=43088699) (u:=3) (by decide) (by norm_num1) (by decide) leaf43088699 <;> decide +kernel
  · apply witness (p:=5) (e:=2) (q:=1581138830087) (u:=1) (by decide) (by norm_num1) (by decide) leaf1581138830087 <;> decide +kernel
  · apply witness (p:=2) (e:=1) (q:=2000000000000000000000003) (u:=13) (by decide) (by norm_num1) (by decide) leaf2000000000000000000000003 <;> decide +kernel
  · apply witness (p:=3) (e:=3) (q:=646330423) (u:=1) (by decide) (by norm_num1) (by decide) leaf646330423 <;> decide +kernel
  · apply witness (p:=2) (e:=2) (q:=20000000000021) (u:=7) (by decide) (by norm_num1) (by decide) leaf20000000000021 <;> decide +kernel
  · apply witness (p:=29) (e:=1) (q:=29000000000000000000000000023) (u:=1) (by decide) (by norm_num1) (by decide) leaf29000000000000000000000000023 <;> decide +kernel
  · apply witness (p:=2) (e:=1) (q:=20000000000000000000000000131) (u:=15) (by decide) (by norm_num1) (by decide) leaf20000000000000000000000000131 <;> decide +kernel
  · apply witness (p:=31) (e:=1) (q:=3100000000000000000000000000291) (u:=1) (by decide) (by norm_num1) (by decide) leaf3100000000000000000000000000291 <;> decide +kernel
end MurthySignature
namespace MurthySignature
open OMA.S_oeis_a086558
theorem of_dusart (hd : MurthyPrefix.dusart) : type_of% @OMA.S_oeis_a086558.main := by
  intro n hn
  by_cases h : n<32
  · exact small n hn h
  · obtain ⟨p,e,u,hp,he,hu,hpu,hfac⟩:=exact_power n (by omega)
    obtain ⟨q,hq,nq,lo,hi⟩:=MurthyPrefix.large_interval hd (by omega) hp.two_le he hu hfac
    have un : u≤n := by rw [hfac];exact Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    exact witness hn hp he hq hu hpu (fun d=> (not_lt_of_ge (Nat.le_of_dvd hu d)) (un.trans_lt nq)) hfac lo.le hi
#print axioms of_dusart
end MurthySignature
