import Mathlib

/-!
# Uniformly few deep values on Euler-corrected Bernoulli branches

For a prime p ≥ 5 and an even residue 2 ≤ l < p−1, let t be the p-adic
valuation of the numerator of B_l. Among branch indices i ≤ M, at most
2t satisfy |F(i)|_p M^(2t) < |F(0)|_p. Summing over all eligible
primes and residues up to P gives a total at most 6(P+1)^2, even with
independent choices of M on each branch.

The classical higher Kummer congruences are proved here from Faulhaber's
formula by permuting the units modulo a common multiple. The node estimate
uses finite rational interpolation and remaindering over the integers.
For the classical branch interpretation see Bernd C. Kellner,
“On irregular prime power divisors of the Bernoulli numbers”, Definition 4.2
and Proposition 4.26. Application to Adamchuk's tangent-numerator conjecture
is described in the accompanying manuscript.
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

/-- Division and remainder weight for multiplication by a unit modulo M. -/
def slot (M c i a:ℕ) : ℚ := (((c*i)/M:ℕ):ℚ)*(((c*i)%M:ℕ):ℚ)^(a-1)

private theorem sum_multiple (p m:ℕ) (hp:0 < p) (f:ℕ→ℚ) :
    (∑ i∈(range (p*m)).filter (fun i=>p∣i),f i)=∑ h∈range m,f (p*h) := by
  symm
  apply Finset.sum_bij (fun h _ => p*h)
  · intro h hh
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hh) hp),dvd_mul_right ..⟩
  · intro i _ j _ e;exact Nat.eq_of_mul_eq_mul_left hp e
  · rintro i hi
    obtain ⟨h,dh⟩ := mem_filter.mp hi
    obtain ⟨k,rfl⟩ := dh
    exact ⟨k,mem_range.mpr ((Nat.mul_lt_mul_left hp).mp (mem_range.mp h)),rfl⟩
  · intros;rfl

private theorem slot_multiple (p m c h a:ℕ) (hp:0 < p) :
    slot (p*m) c (p*h) a=(p:ℚ)^(a-1)*slot m c h a := by
  unfold slot
  rw [show c*(p*h)=p*(c*h) by ring,Nat.mul_div_mul_left _ _ hp,Nat.mul_mod_mul_left]
  push_cast
  ring

/-- Removing p-multiples from the modular permutation gives the Euler-corrected
Bernoulli value as an integer sum up to an integral multiple of D. -/
theorem unit_slice {D p m c a:ℕ} (hp:0 < p) (hm:0 < m) (ha:0 < a)
    (hd:D*a∣m) (cop:c.Coprime (p*m))
    (F:Rel D (powerMean a m) (bernoulli a/a))
    (F':Rel D (powerMean a (p*m)) (bernoulli a/a)) :
    Rel D (((c:ℚ)^a-1)*((1-(p:ℚ)^(a-1))*(bernoulli a/a)))
      (∑ i∈(range (p*m)).filter (fun i=>¬p∣i),slot (p*m) c i a) := by
  have generic (h:ℕ) (ht : 0 < h) (mult:D*a∣h) (cp:c.Coprime h)
      (ff:Rel D (powerMean a h) (bernoulli a/a)) :
      Rel D (((c:ℚ)^a-1)*(bernoulli a/a)) (∑ i∈range h,slot h c i a) := by
    have v := rel_scale ((c:ℤ)^a-1) (rel_symm ff)
    push_cast at v
    exact rel_trans v (perm_mean D h c a ht ha mult cp)
  have H1 := generic (p*m) (Nat.mul_pos hp hm) (hd.trans (dvd_mul_left ..)) cop F'
  have H2 := rel_scale (-(p:ℤ)^(a-1)) (generic m hm hd (cop.of_dvd_right (dvd_mul_left ..)) F)
  push_cast at H2
  have sum := rel_add H1 H2
  convert sum using 1
  · ring
  · have split := Finset.sum_filter_add_sum_filter_not (range (p*m)) (fun i=>p∣i) (slot (p*m) c · a)
    rw [sum_multiple p m hp,show (fun h => slot (p*m) c (p*h) a) =
      (fun h => (p:ℚ)^(a-1)*slot m c h a) from funext (fun h => slot_multiple _ _ _ _ _ hp),
      ←Finset.mul_sum] at split
    linear_combination split
end KummerTwo

namespace KummerTwo
open Finset
variable {p:ℕ} [Fact p.Prime]
def Near (p D:ℕ) (x y:ℚ) := padicNorm p (x-y)≤padicNorm p D

theorem near_rel {D x y} (h:Rel D x y) : Near p D x y := by
  obtain ⟨z,hz⟩ := h;unfold Near;rw [hz,padicNorm.mul]
  exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)
omit [Fact p.Prime] in
theorem near_refl (D:ℕ) (x:ℚ) : Near p D x x := by simp [Near,padicNorm.nonneg]
theorem near_trans {D x y z} (h:Near p D x y) (h':Near p D y z) : Near p D x z := by
  unfold Near at *
  exact (show x-z=(x-y)+(y-z) by ring) ▸ padicNorm.nonarchimedean.trans (max_le h h')
theorem near_sum {D:ℕ} {ι} (S:Finset ι) (f g:ι→ℚ) (h:∀ i∈S,Near p D (f i) (g i)) :
    Near p D (∑ i∈S,f i) (∑ i∈S,g i) := by
  unfold Near;rw [←Finset.sum_sub_distrib]
  exact padicNorm.sum_le' h (padicNorm.nonneg _)
theorem near_scale {D x y} (s:ℚ) (h:Near p D x y) (hs:padicNorm p s≤1) :
    Near p D (s*x) (s*y) := by
  unfold Near;rw [←mul_sub,padicNorm.mul]
  exact (mul_le_mul_of_nonneg_right hs (padicNorm.nonneg _)).trans (by simpa [Near] using h)
theorem near_integral {D x y} (h:Near p D x y) (hy:padicNorm p y≤1) : padicNorm p x≤1 := by
  rw [show x=(x-y)+y by ring]
  exact padicNorm.nonarchimedean.trans (max_le (h.trans (padicNorm.of_nat _)) hy)

theorem near_difference {D j:ℕ} {f g:ℕ→ℚ} (h:∀ n≤j,Near p D (f n) (g n)) :
    Near p D (((fwdDiff 1)^[j]) f 0) (((fwdDiff 1)^[j]) g 0) := by
  simp only [fwdDiff_iter_eq_sum_shift,smul_eq_mul,zsmul_eq_mul,zero_add,mul_one]
  apply near_sum
  intro i hi
  exact near_scale _ (h i (by have := mem_range.mp hi;omega)) (padicNorm.of_int _)

theorem geometric_difference (r:ℚ) (j:ℕ) :
    (fwdDiff 1)^[j] (fun n:ℕ=>r^n) = fun n => (r-1)^j*r^n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    funext n;change (r-1)^j*r^(n+1)-(r-1)^j*r^n=_
    rw [pow_succ r n,pow_succ (r-1) j];ring

theorem near_geometric_sum (j:ℕ) {ι} (S:Finset ι) (q r:ι→ℤ)
    (dvd:∀ i∈S,(p:ℤ)∣r i-1) :
    Near p (p^j) (((fwdDiff 1)^[j]) (fun n:ℕ=>∑ i∈S,(q i:ℚ)*(r i:ℚ)^n) 0) 0 := by
  let g (i:ι):ℕ→ℚ := (q i:ℚ) • fun n:ℕ => (r i:ℚ)^n
  change Near p (p^j) (((fwdDiff 1)^[j]) (fun n => ∑ i∈S,g i n) 0) 0
  rw [show (fun n => ∑ i∈S,g i n) = ∑ i∈S,g i by funext n; simp, fwdDiff_iter_finsetSum,Finset.sum_apply]
  have s := near_sum (p:=p) (D:=p^j) S (fun i => ((fwdDiff 1)^[j]) (g i) 0) (fun _ => 0) (fun i hi => ?_)
  · simpa using s
  · dsimp only [g]
    rw [fwdDiff_iter_const_smul,geometric_difference]
    simp only [Pi.smul_apply,smul_eq_mul,pow_zero,mul_one]
    obtain ⟨k,hk⟩ := dvd i hi
    apply near_rel
    refine ⟨q i*k^j,?_⟩
    have e : (r i:ℚ)-1=(p:ℚ)*k := by exact_mod_cast hk
    rw [e];push_cast;ring
end KummerTwo

namespace KummerTwo
open Finset

theorem same_twist (p j l M:ℕ) (hp:p.Prime) (hp5:5≤p) (hM:0<M) (dm:p∣M)
    (np:¬(p-1)∣l) : ∃ c:ℕ, c.Coprime M ∧ 0<c ∧ ¬p∣c^l-1 ∧
      ∀ s:ℕ, c^(l+(p-1)*s)≡c^l [MOD p^j] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,cop,nond⟩ := generator p M hM dm
  have pm : p≡1 [MOD p-1] := by
    conv_lhs => rw [show p=(p-1)+1 by omega]
    simp
  have pl : p^j*l≡l [MOD p-1] := by simpa using (pm.pow j).mul_right l
  have nd := nond (p^j*l) (fun d => np ((pl.dvd_iff (dvd_refl _)).mp d))
  rw [pow_mul] at nd
  have c0 : 0<g^(p^j) := by
    by_contra! z
    have ze : g^(p^j)=0 := by omega
    have ln : l≠0 := by rintro rfl;exact np (dvd_zero _)
    simp [ze,ln] at nd
  refine ⟨g^(p^j),cop.pow_left _,c0,nd,?_⟩
  intro s
  cases j with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ j =>
    have gp := (cop.of_dvd_right dm).pow_right (j+1)
    have z := (Nat.ModEq.pow_totient gp).pow p
    rw [Nat.totient_prime_pow hp (by omega),one_pow,←pow_mul] at z
    simp only [Nat.add_sub_cancel] at z
    have e : (g^p^(j+1))^(p-1)≡1 [MOD p^(j+1)] := by
      rw [←pow_mul];convert z using 2;rw [pow_succ];ring
    have e' := (e.pow s).mul_left ((g^p^(j+1))^l)
    simpa only [pow_add,pow_mul,one_pow,mul_one] using e'

def branchValue (p l n:ℕ) : ℚ :=
  let k:=l+(p-1)*n
  (1-(p:ℚ)^(k-1))*(bernoulli k/(k:ℚ))

theorem twist_unit {p c l:ℕ} [Fact p.Prime] (hc:0<c) (hu:¬p∣c^l-1) :
    padicNorm p ((c:ℚ)^l-1)=1 := by
  rw [←show ((c^l-1:ℕ):ℚ)=(c:ℚ)^l-1 by rw [Nat.cast_sub (by exact Nat.pow_pos hc),Nat.cast_pow,Nat.cast_one]]
  exact (padicNorm.nat_eq_one_iff _).mpr hu

theorem twist_approx {D p c l k:ℕ} [Fact p.Prime] (hc:0<c) (hu:¬p∣c^l-1)
    (eq:c^k≡c^l [MOD D]) (cp:p∣D) (v:ℚ) (z:ℤ)
    (h:Rel D (((c:ℚ)^k-1)*v) (z:ℚ)) : Near p D (((c:ℚ)^l-1)*v) (z:ℚ) := by
  have e := Nat.ModEq.of_dvd cp eq
  have nd : ¬p∣c^k-1 := by
    have s := Nat.ModEq.sub_right (show 1≤c^k from Nat.pow_pos hc) (show 1≤c^l from Nat.pow_pos hc) e
    exact fun d => hu ((s.dvd_iff (dvd_refl _)).mp d)
  have norm := twist_unit hc nd
  have b := near_integral (near_rel (p:=p) h) (padicNorm.of_int _)
  rw [padicNorm.mul,norm,one_mul] at b
  have base := rel_pow eq.symm
  have adjusted : Near p D ((c:ℚ)^l-1) ((c:ℚ)^k-1) := by
    unfold Near
    rw [sub_sub_sub_cancel_right]
    simpa only [Nat.cast_pow,Near] using near_rel (p:=p) base
  exact near_trans (by simpa only [mul_comm v] using near_scale v adjusted b) (near_rel h)
end KummerTwo

namespace KummerTwo
open Finset
/-- Classical higher Kummer congruences for the Euler-corrected Bernoulli
branch, including the case of vanishing first finite difference. -/
theorem higher_kummer {p l j:ℕ} (hp:p.Prime) (hp5:5≤p) (hl:0<l)
    (np:¬(p-1)∣l) (hj:0<j) :
    Near p (p^j) (((fwdDiff 1)^[j]) (branchValue p l) 0) 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let D:=p^j
  let k (s:ℕ):=l+(p-1)*s
  have pd : 0 < D := pow_pos hp.pos _
  have ek (s:ℕ) : 0 < k s := by dsimp [k];omega
  have F (s) := faulhaber D (k s) pd (ek s)
  choose d hd fd using F
  let m:=∏ s∈range (j+1), d s*(D*k s)
  have hm : 0 < m := Finset.prod_pos (fun s _ => Nat.mul_pos (hd s) (Nat.mul_pos pd (ek s)))
  have mult (s:ℕ) (hs:s≤j) : d s*(D*k s)∣m :=
    Finset.dvd_prod_of_mem _ (mem_range.mpr (by omega))
  obtain ⟨c,cop,hc,hu,e⟩ := same_twist p j l (p*m) hp hp5 (Nat.mul_pos hp.pos hm) (dvd_mul_right ..) np
  let I:=(range (p*m)).filter (fun i=>¬p∣i)
  let rem (i:ℕ):=c*i%(p*m)
  let q (i:ℕ):ℤ:=((c*i/(p*m)*(rem i)^(l-1):ℕ):ℤ)
  let r (i:ℕ):ℤ:=(((rem i)^(p-1):ℕ):ℤ)
  let model (s:ℕ):ℚ:= ∑ i∈I,(q i:ℚ)*(r i:ℚ)^s
  let unit:ℚ:=(c:ℚ)^l-1
  have clos (s) (hs:s≤j) : Near p D (unit*branchValue p l s) (model s) := by
    have mul := mult s hs
    have dm := (dvd_mul_right (d s) _).trans mul
    have sm := unit_slice hp.pos hm (ek s) ((dvd_mul_left (D*k s) _).trans mul) cop
      (fd s m hm dm) (fd s _ (Nat.mul_pos hp.pos hm) (dm.trans (dvd_mul_left ..)))
    let Z:ℤ := ∑ i∈I, q i * (r i)^s
    have modz : model s=(Z:ℚ) := by simp [Z,model]
    have expression : (∑ i∈I,slot (p*m) c i (k s))=model s := by
      apply Finset.sum_congr rfl
      intro i _
      have poweq : k s - 1 = (l-1)+(p-1)*s := by dsimp [k];omega
      simp only [slot,q,r,poweq,pow_add,pow_mul,Nat.cast_mul,Nat.cast_pow,Int.cast_mul,Int.cast_pow,Int.cast_natCast,rem,mul_assoc]
    rw [modz] at expression ⊢
    rw [show ((range (p*m)).filter fun i=>¬p∣i)=I from rfl,expression] at sm
    have div : p∣D := dvd_pow_self p hj.ne'
    exact twist_approx hc hu (e s) div _ Z sm
  have ok (i:ℕ) (hi:i∈I) : (p:ℤ)∣r i-1 := by
    have ni := (mem_filter.mp hi).2
    have cp := cop.of_dvd_right (dvd_mul_right p m)
    have nc : ¬p∣c := (hp.coprime_iff_not_dvd.mp cp.symm)
    have eq := Nat.ModEq.of_dvd (dvd_mul_right p m) (Nat.mod_modEq (c*i) (p*m))
    have nr : ¬p∣rem i := by
      intro dv
      have tmp := (eq.dvd_iff (dvd_refl _)).mp dv
      exact (hp.dvd_mul.mp tmp).elim nc ni
    have pow := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr nr).symm
    rw [Nat.totient_prime hp] at pow
    simpa [r] using pow.symm.dvd
  have estimate := near_trans (near_difference clos) (near_geometric_sum j I q r ok)
  change Near p D (((fwdDiff 1)^[j]) (unit • branchValue p l) 0) 0 at estimate
  rw [fwdDiff_iter_const_smul] at estimate
  change padicNorm p (unit*(((fwdDiff 1)^[j]) (branchValue p l) 0)-0)≤padicNorm p D at estimate
  rw [sub_zero,padicNorm.mul,show padicNorm p unit=1 from twist_unit hc hu,one_mul] at estimate
  simpa only [Near,sub_zero] using estimate
end KummerTwo

namespace Adamchuk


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


end Adamchuk

/-!
# A finite-node p-adic interpolation bound

This is the uniform branch-counting step in the almost-all result for A130654.
The integer-valued factors of a finite polynomial presentation are reduced
modulo a monic node polynomial before rational Lagrange interpolation.
-/
namespace BernoulliInterpolation
open Finset Polynomial
variable (p : ℕ) [Fact p.Prime]

private theorem norm_prod {ι} (s : Finset ι) (f : ι→ℚ) :
    padicNorm p (∏ i∈s,f i)=∏ i∈s,padicNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi e => simp [hi,e]

theorem inverse_difference_le {i j L:ℕ} (hi:i≤L) (hj:j≤L) (ne:i≠j) :
    padicNorm p (((i:ℚ)-j)⁻¹)≤L := by
  let z:ℤ := i-j
  have hn : z≠0 := by dsimp [z];omega
  have A : z.natAbs≤L := by
    rcases le_or_gt i j with H|H
    · rw [show z= -((j-i:ℕ):ℤ) by dsimp [z];omega,Int.natAbs_neg,Int.natAbs_natCast];omega
    · rw [show z=((i-j:ℕ):ℤ) by dsimp [z];omega,Int.natAbs_natCast];omega
  have e : p^padicValNat p z.natAbs≤z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) pow_padicValNat_dvd
  have hz : (z:ℚ)≠0 := by exact_mod_cast hn
  rw [show ((i:ℚ)-j)=(z:ℚ) by dsimp [z];push_cast;rfl,padicNorm.eq_zpow_of_nonzero (inv_ne_zero hz),padicValRat.inv,neg_neg,padicValRat.of_int]
  change (p:ℚ)^((padicValNat p z.natAbs : ℕ):ℤ)≤L
  exact_mod_cast e.trans A

theorem lagrange_bound (s : Finset ℕ) (hs:s.Nonempty) (L:ℕ) (bound:∀ i∈s,i≤L)
    (Q : ℚ[X]) (degree:Q.degree<s.card) :
    ∃ i∈s, padicNorm p (Q.eval 0) ≤ padicNorm p (Q.eval i)*(L:ℚ)^(s.card-1) := by
  classical
  have inj : Set.InjOn (fun i:ℕ => (i:ℚ)) s := fun i _ j _ h => by change (i:ℚ)=(j:ℚ) at h;exact_mod_cast h
  let w (i:ℕ) : ℚ := (Lagrange.basis s (fun i:ℕ=>(i:ℚ)) i).eval 0
  have wbound (i:ℕ) (hi:i∈s) : padicNorm p (w i) ≤ (L:ℚ)^(s.card-1) := by
    change padicNorm p ((evalRingHom 0) (∏ j∈s.erase i,Lagrange.basisDivisor (i:ℚ) j)) ≤ _
    rw [map_prod,norm_prod]
    calc _ ≤ ∏ _j∈s.erase i,(L:ℚ) := by
              apply prod_le_prod (fun _ _ => padicNorm.nonneg _)
              intro j hj
              obtain ⟨nne,mem⟩ := mem_erase.1 hj
              change padicNorm p (Polynomial.eval (0:ℚ) (Lagrange.basisDivisor (i:ℚ) j))≤_
              simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,zero_sub,padicNorm.mul,padicNorm.neg]
              calc _ ≤ padicNorm p (((i:ℚ)-j)⁻¹)*1 :=
                           mul_le_mul_of_nonneg_left (padicNorm.of_nat _) (padicNorm.nonneg _)
                   _ ≤ _ := by simpa using inverse_difference_le p (bound _ hi) (bound _ mem) nne.symm
         _ = _ := by simp [Finset.card_erase_of_mem hi]
  have h := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate inj degree)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at h
  simp only [eval_mul,eval_C] at h
  by_contra! bad
  have impossible := padicNorm.sum_lt (p:=p) hs (F:=fun i:ℕ => Q.eval (i:ℚ) * w i)
    (fun i hi => by rw [padicNorm.mul];exact (mul_le_mul_of_nonneg_left (wbound i hi) (padicNorm.nonneg _)).trans_lt (bad i hi))
  change padicNorm p (∑ i∈s, Q.eval (i:ℚ) * (Lagrange.basis s (fun j:ℕ => (j:ℚ)) i).eval 0) < _ at impossible
  rw [←h] at impossible
  exact (lt_irrefl _ impossible)
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset Polynomial
variable (p : ℕ) [Fact p.Prime]

/-- A finite sum of rationally weighted integer polynomials, sampled at integers. -/
def sample {ι:Type*} (s:Finset ι) (L:ℚ[X]) (w:ι→ℚ) (R:ι→ℤ[X]) (z:ℤ) : ℚ :=
  L.eval (z:ℚ)+∑ i∈s,w i*(R i).eval z

theorem finite_interpolation {ι:Type*} (I:Finset ι) (s:Finset ℕ) (hs:s.Nonempty)
    (M:ℕ) (bounded:∀ i∈s,i≤M) (L:ℚ[X]) (dl:L.degree<s.card)
    (w:ι→ℚ) (R:ι→ℤ[X]) (hn:0<padicNorm p (L.eval 0))
    (small:∀ i∈I,padicNorm p (w i)<padicNorm p (L.eval 0)) :
    ∃ j∈s, padicNorm p (L.eval 0) ≤
      padicNorm p (sample I L w R j)*(M:ℚ)^(s.card-1) := by
  classical
  let g : ℤ[X] := ∏ j∈s,(X-C (j:ℤ))
  have mono : g.Monic := monic_prod_of_monic s _ (fun j _ => monic_X_sub_C _)
  have gd : g.degree=s.card :=
    by rw [degree_eq_natDegree mono.ne_zero];congr 1;exact natDegree_finsetProd_X_sub_C_eq_card s (fun j => (j:ℤ))
  let U (i:ι) := R i %ₘ g
  have du (i:ι) : (U i).degree<s.card := by
    rw [←gd];exact degree_modByMonic_lt _ mono
  let P : ℚ[X] := L+∑ i∈I,C (w i)*(U i).map (Int.castRingHom ℚ)
  have dp : P.degree<s.card := by
    apply (degree_add_le _ _).trans_lt (max_lt dl ?_)
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (by simp)).mpr
    intro i _
    by_cases hw:w i=0
    · simp [hw]
    · rw [degree_C_mul hw]
      exact degree_map_le.trans_lt (du i)
  have ep (z:ℤ) : P.eval (z:ℚ)=sample I L w U z := by
    simp only [P,sample,eval_add,eval_finsetSum,eval_mul,eval_C,eval_map]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact eval₂_at_apply (Int.castRingHom ℚ) z
  have eqnode (j:ℕ) (hj:j∈s) : P.eval (j:ℚ)=sample I L w R j := by
    rw [←Int.cast_natCast (R:=ℚ) j,ep,sample,sample]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    have ez : (evalRingHom (j:ℤ)) g=0 := by
      rw [show g=∏ v∈s,(X-C (v:ℤ)) by rfl,map_prod]
      exact Finset.prod_eq_zero hj (by simp)
    have e := eval₂_modByMonic_eq_self_of_root (f:=RingHom.id ℤ) (p:=R i) (q:=g) (x:=(j:ℤ))
        (by simpa using ez)
    simpa [U] using e
  have tail : padicNorm p (∑ i∈I,w i*((U i).eval 0:ℤ))<padicNorm p (L.eval 0) := by
    apply padicNorm.sum_lt' _ hn
    intro i hi
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans_lt (small i hi)
  have e0 := ep 0
  simp only [sample,Int.cast_zero] at e0
  have norm0 : padicNorm p (P.eval 0)=padicNorm p (L.eval 0) := by
    rw [e0,padicNorm.add_eq_max_of_ne (ne_of_gt tail),max_eq_left tail.le]
  obtain ⟨j,hj,h⟩ := lagrange_bound p s hs M bounded P dp
  exact ⟨j,hj,by rwa [norm0,eqnode j hj] at h⟩
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset Polynomial

def mahler (a:ℕ→ℚ) (n:ℕ) : ℚ := ∑ j∈range (n+1),a j*n.choose j

/-- A branch with Kummer's finite-difference divisibility cannot be very small
on 2t+1 distinct integer nodes bounded by M, where t is the initial valuation. -/
theorem mahler_bound (p:ℕ) [Fact p.Prime] (hp:3≤p) (a:ℕ→ℚ) (t:ℕ)
    (nz:a 0≠0) (ht:padicValRat p (a 0)=t)
    (growth:∀ j, a j≠0 → (j:ℤ)≤padicValRat p (a j))
    (s:Finset ℕ) (M:ℕ) (card:s.card=2*t+1) (bnd:∀ j∈s,j≤M) :
    ∃ i∈s, padicNorm p (a 0) ≤ padicNorm p (mahler a i)*(M:ℚ)^(2*t) := by
  classical
  let d:=2*t+1
  let w (j:ℕ):ℚ := a j/j.factorial
  let R (j:ℕ) := descPochhammer ℤ j
  let L : ℚ[X] := ∑ j∈range d,C (w j)*(R j).map (Int.castRingHom ℚ)
  have hs:s.Nonempty := Finset.card_pos.mp (by omega)
  have dM:d≤M+1 := by
    have sub:s⊆range (M+1) := fun j hj => Finset.mem_range.mpr (by have := bnd j hj;omega)
    have h:=Finset.card_le_card sub
    simpa only [d,card,Finset.card_range] using h
  have E (j n:ℕ) : w j*((R j).eval (n:ℤ):ℤ)=a j*n.choose j := by
    rw [show (R j).eval (n:ℤ)=(n.descFactorial j:ℕ) from descPochhammer_eval_eq_descFactorial ℤ n j, Nat.descFactorial_eq_factorial_mul_choose]
    dsimp [w]
    push_cast
    field_simp
  have EL (n:ℕ) : L.eval (n:ℚ)=∑ j∈range d,a j*n.choose j := by
    simp only [L,eval_finsetSum,eval_mul,eval_C,eval_map]
    apply sum_congr rfl
    intro j _
    have e := eval₂_at_apply (p:=R j) (Int.castRingHom ℚ) (n:ℤ)
    rw [show (n:ℚ)=(Int.castRingHom ℚ) (n:ℤ) by simp,e]
    exact E j n
  have E0 : L.eval 0=a 0 := by
    simpa [d,Finset.sum_range_succ',Nat.choose_eq_zero_of_lt] using EL 0
  have dL : L.degree<s.card := by
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (by simp)).mpr
    intro j hj
    by_cases hw:w j=0
    · simp [hw]
    · rw [degree_C_mul hw]
      apply degree_map_le.trans_lt
      apply degree_le_natDegree.trans_lt
      rw [show (R j).natDegree=j from descPochhammer_natDegree ℤ j,card]
      exact_mod_cast Finset.mem_range.mp hj
  have hn : 0<padicNorm p (L.eval 0) := E0 ▸
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero nz).symm
  have sm (j:ℕ) (hj:j∈Ico d (M+1)) : padicNorm p (w j)<padicNorm p (L.eval 0) := by
    rw [E0]
    by_cases az:a j=0
    · simpa [w,az,E0] using E0 ▸ hn
    have gj := growth j az
    have fl := sub_one_mul_padicValNat_factorial (p:=p) j
    have hfac : 2*padicValNat p j.factorial≤j := by
      calc 2*padicValNat p j.factorial ≤ (p-1)*padicValNat p j.factorial :=
              Nat.mul_le_mul_right _ (by omega)
           _ ≤ j := fl ▸ Nat.sub_le j _
    have v : (t:ℤ)<padicValRat p (w j) := by
      dsimp [w]
      rw [padicValRat.div az (by positivity),padicValRat.of_nat]
      have := (mem_Ico.mp hj).1
      dsimp [d] at this
      omega
    rw [padicNorm.eq_zpow_of_nonzero (show w j≠0 from div_ne_zero az (by positivity)),padicNorm.eq_zpow_of_nonzero nz,ht]
    exact zpow_lt_zpow_right₀ (by exact_mod_cast (Fact.out:p.Prime).one_lt) (by omega)
  obtain ⟨j,hj,H⟩ := finite_interpolation p (Ico d (M+1)) s hs M bnd L dL w R hn sm
  have ej : sample (Ico d (M+1)) L w R j = mahler a j := by
    simp only [sample,Int.cast_natCast,EL,E,mahler]
    rw [Finset.sum_range_add_sum_Ico _ dM]
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by have := bnd j hj;omega))
    intro v _ no
    rw [Nat.choose_eq_zero_of_lt (by simp at no;omega)];simp
  refine ⟨j,hj,?_⟩
  simpa only [E0,ej,card,Nat.add_sub_cancel] using H
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset
/-- At most 2t integers can violate the interpolation threshold. This is
uniform in the prime and does not assume nonsingular Bernoulli branches. -/
theorem branch_card (p:ℕ) [Fact p.Prime] (hp:3≤p) (f:ℕ→ℚ) (t M:ℕ)
    (nz:f 0≠0) (val:padicValRat p (f 0)=t)
    (kummer:∀ j, (fwdDiff 1)^[j] f 0≠0 → (j:ℤ)≤padicValRat p ((fwdDiff 1)^[j] f 0)) :
    ((range (M+1)).filter fun i => padicNorm p (f i)*(M:ℚ)^(2*t)<padicNorm p (f 0)).card≤2*t := by
  let a (j:ℕ) := ((fwdDiff 1)^[j]) f 0
  have eq (n:ℕ) : mahler a n=f n := by
    simpa [mahler,a,nsmul_eq_mul,mul_comm] using (shift_eq_sum_fwdDiff_iter (1:ℕ) f n 0).symm
  by_contra! above
  let B := (range (M+1)).filter fun i => padicNorm p (f i)*(M:ℚ)^(2*t)<padicNorm p (f 0)
  obtain ⟨s,hsub,hs⟩ := Finset.exists_subset_card_eq (s:=B) (show 2*t+1≤B.card from above)
  have bd (i) (hi:i∈s) := (mem_filter.mp (hsub hi)).1
  obtain ⟨i,hi,viol⟩ := mahler_bound p hp a t nz val kummer s M hs
    (fun i hi => by have := mem_range.mp (bd i hi);omega)
  have lt := (mem_filter.mp (hsub hi)).2
  rw [eq] at viol
  exact (not_lt_of_ge viol) lt
end BernoulliInterpolation

/-! An elementary uniform height bound for Bernoulli numerators. -/
namespace BernoulliInterpolation
open Finset
theorem real_bound (n:ℕ) : |bernoulli n|≤(2:ℚ)^n*n.factorial := by
  suffices H : ∀ k:ℕ, |bernoulli' k|≤(2:ℚ)^k*k.factorial by
    simpa [bernoulli,abs_mul,abs_pow] using H n
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [bernoulli'_def]
    have terms (i:ℕ) (hi:i∈range k) :
        |(k.choose i:ℚ)/(k-i+1)*bernoulli' i|≤(k.factorial:ℚ)*2^i := by
      have lt := mem_range.mp hi
      have den : (1:ℚ)≤(k:ℚ)-i+1 := by exact_mod_cast (show (1:ℤ)≤(k:ℤ)-i+1 by omega)
      have hchoose : k.choose i*i.factorial≤k.factorial := by
        rw [←Nat.choose_mul_factorial_mul_factorial lt.le]
        exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      have dpos : 0≤(k.choose i:ℚ)/((k:ℚ)-i+1) := div_nonneg (by positivity) (by linarith)
      rw [abs_mul,abs_of_nonneg dpos]
      calc _ ≤ ((k.choose i:ℚ)/((k:ℚ)-i+1))*((2:ℚ)^i*i.factorial) := by gcongr;exact ih i lt
           _ ≤ (k.choose i:ℚ)*((2:ℚ)^i*i.factorial) := by gcongr;exact div_le_self (by positivity) den
           _ = ((k.choose i*i.factorial:ℕ):ℚ)*2^i := by push_cast;ring
           _ ≤ _ := by gcongr
    have fac : (1:ℚ)≤k.factorial := by exact_mod_cast Nat.factorial_pos k
    have S := (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum terms)
    have eq : ∑ i∈range k,(k.factorial:ℚ)*2^i=k.factorial*((2:ℚ)^k-1) := by
      rw [←Finset.mul_sum]
      congr 1;convert geom_sum_mul (2:ℚ) k using 1; norm_num
    rw [eq] at S
    have tr := abs_sub (1:ℚ) (∑ j∈range k,(k.choose j:ℚ)/(k-j+1)*bernoulli' j)
    norm_num only [abs_one] at tr
    linarith

theorem denominator_bound (k:ℕ) (_hk:0<k) : (bernoulli (2*k)).den≤(2*k+1).factorial := by
  let D := (2*k+1).factorial
  have hD : 0<D := Nat.factorial_pos _
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  let S := (range (2*k+2)).filter (fun p => p.Prime ∧ p-1∣2*k)
  have zsum : (∑ p∈S,(1:ℚ)/p)*D = ((∑ p∈S,D/p:ℕ):ℚ) := by
    rw [Finset.sum_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have mem := mem_filter.mp hp
    have pp : p.Prime := mem.2.1
    have div : p∣D := Nat.dvd_factorial pp.pos (by have := mem_range.mp mem.1;omega)
    rw [Nat.cast_div div (by exact_mod_cast pp.ne_zero : (p:ℚ)≠0)]
    ring
  let b : ℤ := z*D-(∑ p∈S,D/p:ℕ)
  have exacteq : bernoulli (2*k)=Rat.divInt b D := by
    rw [Rat.divInt_eq_div]
    apply (eq_div_iff (by exact_mod_cast hD.ne' : ((D:ℤ):ℚ)≠0)).mpr
    change (z:ℚ)=bernoulli (2*k)+∑ p∈S,1/(p:ℚ) at hz
    simp only [b,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    rw [hz,←zsum];ring
  have dvd := Rat.den_dvd b D
  rw [←exacteq,Int.natCast_dvd_natCast] at dvd
  exact Nat.le_of_dvd hD dvd

theorem numerator_bound (l:ℕ) (hl:0<l) (el:Even l) :
    (bernoulli l).num.natAbs ≤ (l+1)^(3*(l+1)) := by
  obtain ⟨k,e⟩ := el
  have dk := denominator_bound k (by omega)
  rw [show 2*k=l by omega] at dk
  have eq := congrArg abs (Rat.mul_den_eq_num (bernoulli l))
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤((bernoulli l).den:ℚ))] at eq
  have pre : ((bernoulli l).num.natAbs:ℚ)≤(2:ℚ)^l*l.factorial*(l+1).factorial := by
    have cast (z:ℤ) : (z.natAbs:ℚ)=|(z:ℚ)| := by
      cases z <;> simp
      rename_i n
      rw [abs_of_nonpos (by have := Nat.cast_nonneg (α:=ℚ) n;linarith)];ring
    rw [cast,←eq]
    exact mul_le_mul (real_bound l) (by exact_mod_cast dk) (by positivity) (by positivity)
  have H : (bernoulli l).num.natAbs≤2^l*l.factorial*(l+1).factorial := by exact_mod_cast pre
  apply H.trans
  calc _ ≤ (l+1)^l*(l+1)^l*(l+1)^(l+1) := by
              gcongr
              · omega
              · exact (Nat.factorial_le_pow l).trans (Nat.pow_le_pow_left (by omega) _)
              · exact Nat.factorial_le_pow _
       _ = (l+1)^(l+l+(l+1)) := by rw [←pow_add,←pow_add]
       _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset

theorem factor_mass (n b k : ℕ) (s:Finset ℕ) (hb:1<b)
    (height:n≤b^k) (prime:∀ p∈s,p.Prime) (large:∀ p∈s,b≤p) :
    ∑ p∈s,padicValNat p n ≤ k := by
  classical
  by_cases z:n=0
  · simp [z]
  have he := Nat.prod_factorization_pow_eq_self z
  have hd := Finset.prod_dvd_prod_of_subset s (s ∪ n.factorization.support)
      (fun p => p^(n.factorization p)) Finset.subset_union_left
  have ef := n.factorization.prod_of_support_subset (s:=s∪n.factorization.support)
      Finset.subset_union_right (fun p v => p^v) (by simp)
  rw [←ef,he] at hd
  have bound : b^(∑ p∈s,padicValNat p n) ≤ n := by
    rw [←Finset.prod_pow_eq_pow_sum]
    apply (Finset.prod_le_prod' (g:=fun p => p^(n.factorization p)) ?_).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero z) hd)
    intro p hp; rw [Nat.factorization_def n (prime p hp)]
    exact Nat.pow_le_pow_left (large p hp) _
  by_contra! h
  exact (not_le_of_gt (Nat.pow_lt_pow_right hb h)) (bound.trans height)

theorem branch_mass (P:ℕ) :
    (∑ p∈range (P+1),∑ l∈range P, if p.Prime ∧ Even l ∧ 0<l ∧ l<p-1
      then padicValNat p (bernoulli l).num.natAbs else 0) ≤ 3*(P+1)^2 := by
  classical
  rw [Finset.sum_comm]
  have bound (l:ℕ) (hl:l∈range P) :
      (∑ p∈range (P+1), if p.Prime ∧ Even l ∧ 0<l ∧ l<p-1
        then padicValNat p (bernoulli l).num.natAbs else 0) ≤ 3*(P+1) := by
    let U := (range (P+1)).filter (fun p => p.Prime ∧ Even l ∧ 0<l ∧ l<p-1)
    rw [←Finset.sum_filter]
    change (∑ p∈U,padicValNat p (bernoulli l).num.natAbs)≤_
    rcases U.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨q,hq⟩ := h
    have hL := (Finset.mem_filter.mp hq).2
    apply (factor_mass _ (l+1) (3*(l+1)) U (by omega) (numerator_bound l hL.2.2.1 hL.2.1)
      (fun p hp=> (Finset.mem_filter.mp hp).2.1)
      (fun p hp => by have hp' := (Finset.mem_filter.mp hp).2.2.2.2;omega)).trans
    have := mem_range.mp hl;omega
  apply (Finset.sum_le_sum bound).trans
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  nlinarith
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset KummerTwo

private theorem residue_valuation {p l:ℕ} (hp:p.Prime) (hl:0<l) (el:Even l) (small:l<p-1) :
    bernoulli l≠0 ∧ padicValRat p (bernoulli l) = padicValNat p (bernoulli l).num.natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := el
  have eq : l=2*k := by omega
  have nz := (Adamchuk.bern_principal (q:=3) (by omega : 0<k) (by simp)).1
  rw [←eq] at nz
  refine ⟨nz,?_⟩
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  rw [←eq] at hz
  let S := (range (l+2)).filter (fun q => q.Prime ∧ q-1∣l)
  have sum : padicNorm p (∑ q∈S,(1:ℚ)/q)≤1 := by
    apply padicNorm.sum_le' _ (by norm_num)
    intro q hq
    have H := (mem_filter.mp hq).2
    have nd : ¬p∣q := by
      intro d
      have e := (Nat.prime_dvd_prime_iff_eq hp H.1).mp d
      have b := Nat.le_of_dvd hl H.2
      omega
    rw [padicNorm.div,padicNorm.one,(padicNorm.nat_eq_one_iff _).mpr nd];norm_num
  have hnorm : padicNorm p (bernoulli l)≤1 := by
    change (z:ℚ)=bernoulli l+∑ q∈S,1/(q:ℚ) at hz
    rw [show bernoulli l=(z:ℚ)-(∑ q∈S,1/(q:ℚ)) by linarith]
    exact padicNorm.sub.trans (max_le (padicNorm.of_int _) sum)
  rw [padicNorm.eq_zpow_of_nonzero nz,←zpow_zero (p:ℚ)] at hnorm
  have v := (zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.one_lt : 1<(p:ℚ))).mp hnorm
  by_cases nd : p∣(bernoulli l).den
  · have nn : ¬p∣(bernoulli l).num.natAbs := by
      intro d
      have impossible := Nat.dvd_gcd d nd
      rw [(bernoulli l).reduced.gcd_eq_one] at impossible
      exact hp.not_dvd_one impossible
    change -((padicValNat p (bernoulli l).num.natAbs:ℤ)-_)≤0 at v
    rw [padicValNat.eq_zero_of_not_dvd nn] at v
    have pos : 1≤padicValNat p (bernoulli l).den := (padicValNat_dvd_iff_le (Rat.den_nz _)).mp (by simpa using nd)
    omega
  · change (padicValNat p (bernoulli l).num.natAbs:ℤ)-_=_
    simp [padicValNat.eq_zero_of_not_dvd nd]

theorem actual_branch_card {p l:ℕ} (hp:p.Prime) (hp5:5≤p) (hl:2≤l) (el:Even l)
    (small:l<p-1) (M:ℕ) :
    ((range (M+1)).filter fun i =>
      padicNorm p (branchValue p l i)*(M:ℚ)^(2*padicValNat p (bernoulli l).num.natAbs)
      <padicNorm p (branchValue p l 0)).card≤2*padicValNat p (bernoulli l).num.natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨bn,bv⟩ := residue_valuation hp (by omega) el small
  have hpl : ¬p∣l := fun d => (by have := Nat.le_of_dvd (by omega : 0<l) d;omega)
  have u := twist_unit (p:=p) (c:=p) (l:=l-1) hp.pos (by
    have ep := dvd_pow_self p (show l-1≠0 by omega)
    have pos := Nat.pow_pos (n:=l-1) hp.pos
    intro d
    have := Nat.dvd_sub ep d
    rw [show p^(l-1)-(p^(l-1)-1)=1 by omega] at this
    exact hp.not_dvd_one this)
  have u' : padicNorm p (1-(p:ℚ)^(l-1))=1 := by rw [←neg_sub, padicNorm.neg,u]
  have uz : 1-(p:ℚ)^(l-1)≠0 := by intro h;rw [h,padicNorm.zero] at u';norm_num at u'
  have uv : padicValRat p (1-(p:ℚ)^(l-1))=0 := by
    rw [padicNorm.eq_zpow_of_nonzero uz] at u'
    have eq := u'.trans (zpow_zero (p:ℚ)).symm
    have := zpow_right_injective₀ (by positivity : 0<(p:ℚ)) (by exact_mod_cast hp.ne_one : (p:ℚ)≠1) eq
    omega
  have lz : (l:ℚ)≠0 := by exact_mod_cast (show l≠0 by omega)
  have fz : branchValue p l 0≠0 := by simpa [branchValue] using mul_ne_zero uz (div_ne_zero bn lz)
  have val : padicValRat p (branchValue p l 0)=padicValNat p (bernoulli l).num.natAbs := by
    simp only [branchValue,mul_zero,add_zero]
    rw [padicValRat.mul uz (div_ne_zero bn lz),padicValRat.div bn lz,uv,bv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hpl]
    simp
  apply branch_card p (by omega) _ _ M fz val
  intro j nz
  by_cases j0:j=0
  · subst j; simp [val]
  · have h := higher_kummer hp hp5 (by omega : 0<l) (fun d => by have := Nat.le_of_dvd (by omega : 0<l) d;omega) (Nat.pos_of_ne_zero j0)
    unfold Near at h
    rw [sub_zero,Nat.cast_pow,padicNorm.eq_zpow_of_nonzero nz,padicNorm.eq_zpow_of_nonzero (by positivity),padicValRat.pow,padicValRat.self hp.one_lt] at h
    have := (zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.one_lt : 1<(p:ℚ))).mp h
    omega
end BernoulliInterpolation

namespace BernoulliInterpolation
open Finset KummerTwo
/-- Total exceptional nodes over every prime/residue pair up to P; the length
of the sampled branch may be chosen independently for each pair. -/
theorem total_branch_card (P:ℕ) (M:ℕ→ℕ→ℕ) :
    (∑ p∈range (P+1),∑ l∈range P, if p.Prime ∧ 5≤p ∧ Even l ∧ 2≤l ∧ l<p-1 then
      ((range (M p l+1)).filter fun i =>
        padicNorm p (branchValue p l i)*(M p l:ℚ)^(2*padicValNat p (bernoulli l).num.natAbs)
        <padicNorm p (branchValue p l 0)).card else 0)≤6*(P+1)^2 := by
  classical
  let f (p l:ℕ) := if p.Prime ∧ Even l ∧ 0<l ∧ l<p-1 then padicValNat p (bernoulli l).num.natAbs else 0
  apply le_trans (b:=∑ p∈range (P+1),∑ l∈range P,2*f p l)
  swap
  · simp only [←Finset.mul_sum]
    have bound := branch_mass P
    change (∑ p∈range (P+1),∑ l∈range P, f p l)≤_ at bound
    omega
  · apply Finset.sum_le_sum; intro p _
    apply Finset.sum_le_sum; intro l _
    split_ifs with e
    · rw [show f p l=_ from if_pos (show p.Prime ∧ Even l ∧ 0<l ∧ l<p-1 from ⟨e.1,e.2.2.1,by have := e.2.2.2.1;omega,e.2.2.2.2⟩)]
      exact actual_branch_card e.1 e.2.1 e.2.2.2.1 e.2.2.1 e.2.2.2.2 (M p l)
    · omega
end BernoulliInterpolation

#print axioms KummerTwo.higher_kummer

#print axioms BernoulliInterpolation.actual_branch_card

#print axioms BernoulliInterpolation.total_branch_card
