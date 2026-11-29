import Mathlib

/-! Binary row alphabets and every prime-power dilation.

The coefficient extraction follows the approach used by @0thomas for A172671 (#113031) and the Hardin array proof. The arithmetic and finite word-count statement are developed in the A172572 project. -/

/-! Splitting the factorial into multiples of p and its complementary factors. -/
namespace BalaUnits

def unitFact (p N : ℕ) : ℕ :=
  ∏ i ∈ Finset.range N, if p ∣ i+1 then 1 else i+1

theorem factorial_split {p : ℕ} (N : ℕ) :
    N.factorial = unitFact p N * p^(N/p) * (N/p).factorial := by
  induction N with
  | zero => simp [unitFact]
  | succ n ih =>
    have step : unitFact p (n+1)=unitFact p n * (if p ∣ n+1 then 1 else n+1) := Finset.prod_range_succ ..
    rw [Nat.factorial_succ,ih,step]
    by_cases h : p ∣ n+1
    · have scale : p*(n/p+1)=n+1 := by rw [←Nat.succ_div_of_dvd h,Nat.mul_div_cancel' h]
      rw [if_pos h,Nat.succ_div_of_dvd h,Nat.factorial_succ,pow_succ]
      calc
        (n+1)*(unitFact p n*p^(n/p)*(n/p).factorial)
          = (p*(n/p+1))*(unitFact p n*p^(n/p)*(n/p).factorial) := by rw [scale]
        _ = _ := by ring
    · rw [if_neg h,Nat.succ_div_of_not_dvd h];ring

theorem scale_eq {α : Type*} (B : Finset α) (v : α → ℕ) {p : ℕ} (hp : p.Prime) :
    Nat.multinomial B (fun e => p*v e) * (∏ e ∈ B, unitFact p (p*v e)) =
      Nat.multinomial B v * unitFact p (p*(∑ e ∈ B, v e)) := by
  have split (k : ℕ) : (p*k).factorial = unitFact p (p*k) * p^k * k.factorial := by
    simpa only [Nat.mul_div_cancel_left _ hp.pos] using factorial_split (p:=p) (p*k)
  have A := Nat.multinomial_spec B (fun e => p*v e)
  simp only [←Finset.mul_sum,split,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at A
  let D := (∏ i ∈ B, (v i).factorial)
  let T := (∑ i ∈ B, v i)
  have small : D * Nat.multinomial B v = T.factorial := Nat.multinomial_spec B v
  apply Nat.mul_right_cancel (m:=p^T * D)
  · exact Nat.mul_pos (pow_pos hp.pos _) (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  calc
    _ = (∏ e ∈ B, unitFact p (p*v e)) * p^T * D * Nat.multinomial B (fun e => p*v e) := by ac_rfl
    _ = unitFact p (p*T)*p^T*T.factorial := A
    _ = _ := by rw [←small];ac_rfl

end BalaUnits


namespace BinaryTower

variable {κ : Type*} [DecidableEq κ]

private theorem sum_residue_dvd {α : Type*} (B : Finset α) (v : α → ℕ) (q : ℕ)
    (h : q ∣ ∑ e ∈ B, v e) : q ∣ ∑ e ∈ B, v e % q := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Finset.sum_nat_mod]
  exact Nat.mod_eq_zero_of_dvd h

theorem double_residue (B : Finset (Finset κ)) (v : Finset κ → ℕ) {q : ℕ}
    (hq : 0 < q) (ht : q ∣ ∑ e ∈ B, v e)
    (hm : ∀ c : κ, q ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (bad : ∃ e ∈ B, ¬q ∣ v e) : 2 * q ≤ ∑ e ∈ B, v e % q := by
  classical
  obtain ⟨e, he, hbad⟩ := bad
  have hepos : 0 < v e % q := Nat.pos_of_ne_zero (fun h => hbad (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨k, hk⟩ := sum_residue_dvd B v q ht
  have hle := Finset.single_le_sum (f := fun i => v i % q) (fun i _ => Nat.zero_le _) he
  suffices hk2 : 2 ≤ k by simpa [hk, Nat.mul_comm q] using Nat.mul_le_mul_right q hk2
  by_contra! hsmall
  have hk1 : k = 1 := by
    cases k with
    | zero => simp only [Nat.mul_zero] at hk; omega
    | succ k => omega
  subst k
  simp only [Nat.mul_one] at hk
  have exists_other : ∃ d ∈ B, d ≠ e ∧ 0 < v d % q := by
    by_contra! h
    have hone : (∑ i ∈ B, v i % q) = v e % q := by
      apply Finset.sum_eq_single e
      · intro d hd hne
        have := h d hd hne
        omega
      · simp [he]
    have := Nat.mod_lt (v e) hq
    omega
  obtain ⟨d, hd, hde, hdpos⟩ := exists_other
  have impossible (c : κ) (a b : Finset κ) (ha : a ∈ B) (hb : b ∈ B)
      (ha' : 0 < v a % q) (hb' : 0 < v b % q) (hc : c ∈ a) (hc' : c ∉ b) : False := by
    have haL := Finset.single_le_sum (f := fun i => v i % q) (fun i _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨ha, hc⟩ : a ∈ B.filter (c ∈ ·))
    have hbL := Finset.single_le_sum (f := fun i => v i % q) (fun i _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hb, hc'⟩ : b ∈ B.filter (c ∉ ·))
    have sumBoth := Finset.sum_filter_add_sum_filter_not B (fun i => c ∈ i) (fun i => v i % q)
    obtain ⟨u, hu⟩ := sum_residue_dvd _ v q (hm c)
    have hu0 : u ≠ 0 := by intro h; simp only [h, Nat.mul_zero] at hu; omega
    have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hu0)
    omega
  apply hde
  ext c
  constructor
  · intro hc
    by_contra h
    exact impossible c d e hd he hdpos hepos hc h
  · intro hc
    by_contra h
    exact impossible c e d he hd hepos hdpos hc h

end BinaryTower


namespace BinaryTower

open Finset

variable {α κ : Type*}

theorem levels (B : Finset α) (v : α → ℕ) {p z : ℕ} (hp : p.Prime)
    (hz : Nat.log p (∑ e ∈ B, v e) < z) :
    (Nat.multinomial B v).factorization p =
      ∑ j ∈ Ico 1 z, (∑ e ∈ B, v e % p^j) / p^j := by
  classical
  have hs := congrArg (fun k : ℕ => k.factorization p) (Nat.multinomial_spec B v)
  simp only [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr (fun e _ => Nat.factorial_ne_zero _))
    (Nat.multinomial_pos B v).ne', Finsupp.add_apply, Nat.factorization_prod_apply
    (fun (e : α) (_ : e ∈ B) => Nat.factorial_ne_zero (v e)),
    Nat.factorization_factorial hp hz] at hs
  have he : ∀ e ∈ B, Nat.log p (v e) < z := fun e hem =>
    (Nat.log_mono_right (Finset.single_le_sum (fun i _ => Nat.zero_le (v i)) hem)).trans_lt hz
  have hs' : (∑ j ∈ Ico 1 z, ∑ e ∈ B, v e / p^j) + (Nat.multinomial B v).factorization p =
      ∑ j ∈ Ico 1 z, (∑ e ∈ B, v e) / p^j := by
    rw [Finset.sum_comm]
    convert hs using 2
    exact Finset.sum_congr rfl (fun e hem => (Nat.factorization_factorial hp (he e hem)).symm)
  have hsplit (q : ℕ) (hq : 0 < q) : (∑ e ∈ B, v e) / q =
      (∑ e ∈ B, v e / q) + (∑ e ∈ B, v e % q) / q := by
    have h : (∑ e ∈ B, v e) = (∑ e ∈ B, v e % q) + q * (∑ e ∈ B, v e / q) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => (Nat.mod_add_div (v e) q).symm)
    conv_lhs => rw [h]
    rw [Nat.add_mul_div_left _ _ hq, Nat.add_comm]
  have htotal := Finset.sum_congr (s₁ := Ico 1 z) rfl
    (fun j _ => hsplit (p^j) (pow_pos hp.pos j))
  rw [htotal, Finset.sum_add_distrib] at hs'
  omega

theorem margin_valuation [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {p s R : ℕ} (hp : p.Prime) (hT : p^R ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, p^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hex : ∀ j, s < j → j ≤ R → ∃ e ∈ B, ¬p^j ∣ v e) :
    2 * (R - s) ≤ (Nat.multinomial B v).factorization p := by
  classical
  let z := Nat.log p (∑ e ∈ B, v e) + R + 1
  rw [levels B v hp (show Nat.log p (∑ e ∈ B, v e) < z by dsimp [z]; omega)]
  calc
    2 * (R - s) = ∑ _j ∈ Ioc s R, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ Ioc s R, (∑ e ∈ B, v e % p^j) / p^j := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hj
      apply (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2
      have hd : p^j ∣ p^R := pow_dvd_pow p h2
      exact double_residue B v (pow_pos hp.pos j) (hd.trans hT) (fun c => hd.trans (hc c))
        (hex j h1 h2)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hj
      apply Finset.mem_Ico.mpr
      dsimp [z]
      omega

end BinaryTower


namespace BinaryTower

open Finset BalaUnits

private def units (p P : ℕ) := (Icc 1 P).filter fun t => ¬ p ∣ t

private theorem halves {p P : ℕ} (hd : p ∣ P) (hm : ∀ t, 2*t=P → p ∣ t)
    (f : ℕ → ℕ) :
    (∏ t ∈ units p P, f t) =
      ∏ t ∈ (units p P).filter (fun t => 2*t < P), (f t * f (P-t)) := by
  classical
  let b := units p P
  have refl (t : ℕ) (ht : t ∈ b) : P-t ∈ b ∧ t < P ∧ 2*t ≠ P := by
    obtain ⟨ht', hu⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht'
    have h3 : t ≠ P := fun h => hu (h ▸ hd)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
       by omega, fun h => hu (hm t h)⟩
    exact fun h => hu ((Nat.dvd_sub_iff_right h2 hd).mp h)
  have hh : (∏ t ∈ b.filter (fun t => ¬ 2*t < P), f t) =
      ∏ t ∈ b.filter (fun t => 2*t < P), f (P-t) := by
    refine Finset.prod_bij' (fun t _ => P-t) (fun t _ => P-t) ?_ ?_ ?_ ?_ ?_
    all_goals intro t ht; obtain ⟨hb,h⟩ := Finset.mem_filter.mp ht; obtain ⟨hb',hle,hne⟩ := refl t hb
    · exact Finset.mem_filter.mpr ⟨hb', by omega⟩
    · exact Finset.mem_filter.mpr ⟨hb', by omega⟩
    · omega
    · omega
    · congr 1; omega
  change (∏ t ∈ b, f t) = _
  rw [← Finset.prod_filter_mul_prod_filter_not b (fun t => 2*t<P) f, hh, Finset.prod_mul_distrib]

private theorem chunk (p P h : ℕ) (hd : p ∣ P) (hm : ∀ t, 2*t=P → p ∣ t) :
    (∏ t ∈ units p P, (h*P+t)) ≡ ∏ t ∈ units p P, t [MOD P^2] := by
  rw [halves hd hm, halves hd hm (fun t => t)]
  apply Nat.ModEq.prod
  intro t ht
  have ht' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  rw [Int.natCast_sub ht']
  refine ⟨-((h:ℤ)*(h+1)), ?_⟩
  ring

private theorem chunk_shift (p P h : ℕ) (hd : p ∣ P) :
    (∏ i ∈ range P, if p ∣ h*P+i+1 then 1 else h*P+i+1) =
      ∏ t ∈ units p P, (h*P+t) := by
  rw [units, Finset.prod_filter]
  rw [show Icc 1 P = Ico 1 (P+1) by ext; simp, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.prod_congr rfl
  intro i _
  have hd' : p ∣ h * P := dvd_mul_of_dvd_right hd h
  simp only [Nat.add_assoc, Nat.dvd_add_right hd', Nat.add_comm 1 i]
  split <;> simp_all

theorem unit_blocks {p s : ℕ} (hp : p.Prime) (hbig : 2 < p^(s+1)) (k : ℕ) :
    unitFact p (p^(s+1)*k) ≡ (unitFact p (p^(s+1)))^k [MOD (p^(s+1))^2] := by
  let P := p^(s+1)
  change unitFact p (P*k) ≡ (unitFact p P)^k [MOD P^2]
  have hd : p ∣ P := by dsimp [P]; exact dvd_pow_self p (by omega)
  have hm : ∀ t, 2*t=P → p ∣ t := by
    intro t ht
    by_contra! h
    have h2 : p ∣ 2 := ((hp.dvd_mul.mp (ht ▸ hd)).resolve_right h)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    cases s with
    | zero => norm_num at hbig
    | succ s =>
      have he : P = 2^s*4 := by dsimp [P]; ring
      exact h ⟨2^s, by omega⟩
  have h0 : unitFact p P = ∏ t ∈ units p P, t := by simpa [unitFact] using chunk_shift p P 0 hd
  induction k with
  | zero => simp [unitFact, Nat.ModEq]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    unfold unitFact at ih ⊢
    rw [Finset.prod_range_add]
    apply ih.mul
    rw [mul_comm P k, chunk_shift p P k hd]
    exact (chunk p P k hd hm).trans (by rw [← h0]; rfl)

end BinaryTower


namespace BinaryTower
open Finset BalaUnits

theorem unit_coprime {p : ℕ} (hp : p.Prime) (n : ℕ) : p.Coprime (unitFact p n) := by
  apply Nat.Coprime.prod_right
  intro i hi
  split_ifs with h
  · exact Nat.coprime_one_right _
  · exact hp.coprime_iff_not_dvd.mpr h

theorem scale_lift {α : Type*} (B : Finset α) (v : α → ℕ) {p k m : ℕ} (hp : p.Prime)
    (hk : p^k ∣ Nat.multinomial B v)
    (hD : unitFact p (p*(∑ e ∈ B,v e)) ≡ ∏ e ∈ B, unitFact p (p*v e) [MOD p^m]) :
    Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(k+m)] := by
  let U := ∏ e ∈ B, unitFact p (p*v e)
  have hcop : p.Coprime U := Nat.Coprime.prod_right (fun e _ => unit_coprime hp (p*v e))
  apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (k+m))
  rw [mul_comm U, BalaUnits.scale_eq B v hp, mul_comm U]
  obtain ⟨t, ht⟩ := hk
  rw [ht, pow_add]
  simpa only [mul_assoc] using ((hD.mul_left t).mul_left' (p^k))

end BinaryTower


namespace BinaryTower

open Finset BalaUnits

theorem off_mod {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {p r : ℕ} (hp : p.Prime) (hT : p^r ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, p^r ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hb : ∃ e ∈ B, ¬p ∣ v e) : p^(2*r) ∣ Nat.multinomial B v := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.multinomial_pos B v).ne').mpr
  obtain ⟨e, he, h⟩ := hb
  simpa using margin_valuation B v (s := 0) hp hT hc
    (fun j hj _ => ⟨e, he, fun hd => h ((dvd_pow_self p (by omega : j ≠ 0)).trans hd)⟩)

private theorem regular_product {α : Type*} (B : Finset α) (v : α → ℕ) {p s : ℕ}
    (hp : p.Prime) (hbig : 2 < p^(s+1)) (hdiv : ∀ e ∈ B, p^s ∣ v e) :
    unitFact p (p*(∑ e ∈ B, v e)) ≡ ∏ e ∈ B, unitFact p (p*v e) [MOD p^(2*(s+1))] := by
  let w (e : α) := v e / p^s
  have scale (e : α) (he : e ∈ B) : v e = p^s*w e := (Nat.mul_div_cancel' (hdiv e he)).symm
  have scalep (e : α) (he : e ∈ B) : p*(v e) = p^(s+1)*w e := by rw [scale e he, pow_succ]; ring
  have sum_scale : p*(∑ e ∈ B, v e) = p^(s+1) * ∑ e ∈ B, w e := by
    simpa only [Finset.mul_sum] using Finset.sum_congr (s₁ := B) rfl scalep
  rw [show p^(2*(s+1)) = (p^(s+1))^2 by rw [← pow_mul]; congr 1; omega, sum_scale]
  apply (unit_blocks hp hbig _).trans
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Nat.ModEq.prod
  intro e he
  rw [scalep e he]
  exact (unit_blocks hp hbig _).symm

theorem scale_cases {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {p R : ℕ} (hp : p.Prime) (hT : p^R ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, p^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (exceptional : p = 2 → (∃ e ∈ B, ¬2 ∣ v e) →
      Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(2*(R+1))]) :
    Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(2*(R+1))] := by
  let C := (Iic (R+1)).filter fun j => ∀ e ∈ B, p^j ∣ v e
  have hn : C.Nonempty := ⟨0, by simp [C]⟩
  let s := C.max' hn
  have hs : s ∈ C := C.max'_mem hn
  have hs0 := (Finset.mem_filter.mp hs).2
  have above (j : ℕ) (hjs : s < j) (hj : j ≤ R+1) : ∃ e ∈ B, ¬p^j ∣ v e := by
    by_contra! h
    have hm : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hj, h⟩
    have := C.le_max' j hm
    omega
  by_cases hbig : 2 < p^(s+1)
  · have hval := margin_valuation B v (s := s) hp hT hc (fun j hj h => above j hj (by omega))
    have hd := (hp.pow_dvd_iff_le_factorization (Nat.multinomial_pos B v).ne').mpr hval
    exact (scale_lift B v hp hd (regular_product B v hp hbig hs0)).of_dvd
      (pow_dvd_pow p (by omega))
  · have hp2 := hp.two_le
    have hle : p ≤ p^(s+1) := by simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < p from hp.pos) (show 1 ≤ s + 1 by omega))
    have he : p=2 := by omega
    subst p
    have hsZ : s = 0 := by
      by_contra! hz
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ s+1 by omega)
      norm_num at this
      omega
    exact exceptional rfl (by simpa using above 1 (by omega) (by omega))
end BinaryTower

namespace BinaryTower
open Finset BalaUnits
private theorem next (n : ℕ) :
    unitFact 2 (2*(n+1)) = unitFact 2 (2*n) * (2*n+1) := by
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  simp only [unitFact,prod_range_succ]
  rw [if_pos (by omega : 2 ∣ 2*n+1+1),if_neg (by omega : ¬ 2 ∣ 2*n+1),mul_one]
private theorem residue (n : ℕ) : unitFact 2 (2*n) ≡ 3^(n/2) [MOD 4] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [next]
    by_cases h : n%2=0
    · rw [show (n+1)/2=n/2 by omega]
      simpa only [mul_one] using ih.mul (show 2*n+1 ≡ 1 [MOD 4] by change (2*n+1)%4 = 1; omega)
    · rw [show (n+1)/2=n/2+1 by omega,pow_succ]
      exact ih.mul (show 2*n+1 ≡ 3 [MOD 4] by change (2*n+1)%4=3; omega)
theorem dyadic_good {α : Type*} (B : Finset α) (v : α→ℕ)
    (h : ((∑ e ∈ B,v e%2)/2)%2=0) :
    unitFact 2 (2*(∑ e ∈ B,v e)) ≡ ∏ e ∈ B,unitFact 2 (2*v e) [MOD 4] := by
  have split : (∑ e ∈ B,v e)=(∑ e ∈ B,v e%2) + 2*∑ e ∈ B,v e/2 := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => (Nat.mod_add_div _ _).symm)
  have hval : (∑ e ∈ B,v e)/2 = (∑ e ∈ B,v e/2) + 2*(((∑ e ∈ B,v e%2)/2)/2) := by omega
  apply (residue _).trans
  rw [hval,pow_add,pow_mul,←Finset.prod_pow_eq_pow_sum]
  have vanish : (3^2) ^ (((∑ e ∈ B,v e%2)/2)/2) ≡ 1 [MOD 4] := by
    simpa using (show 3^2 ≡ 1 [MOD 4] by decide).pow (((∑ e ∈ B,v e%2)/2)/2)
  have H := Nat.ModEq.prod (s:=B) (fun e _=> (residue (v e)).symm)
  simpa only [mul_one] using H.mul vanish
theorem dyadic_odd {α : Type*} (B : Finset α) (v : α→ℕ) :
    unitFact 2 (2*(∑ e ∈ B,v e)) ≡ ∏ e ∈ B,unitFact 2 (2*v e) [MOD 2] := by
  have odd (n : ℕ) : unitFact 2 (2*n) ≡ 1 [MOD 2] := by
    have h := unit_coprime Nat.prime_two (2*n)
    have hd := Nat.prime_two.coprime_iff_not_dvd.mp h
    change _%2=1
    omega
  apply (odd _).trans
  simpa using Nat.ModEq.prod (s:=B) (fun e _=> (odd (v e)).symm)
end BinaryTower


namespace BinaryTower
open Finset

theorem dyadic_extra {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {R : ℕ} (hT : 2^R ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, 2^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hb : ∃ e ∈ B, ¬2 ∣ v e) (hodd : ((∑ e ∈ B, v e % 2)/2)%2 ≠ 0) :
    2^(2*R+1) ∣ Nat.multinomial B v := by
  classical
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.multinomial_pos B v).ne').mpr
  let z := Nat.log 2 (∑ e ∈ B, v e) + R + 2
  let F (j : ℕ) := (∑ e ∈ B,v e % 2^j)/2^j
  rw [levels B v Nat.prime_two (z := z) (by dsimp [z]; omega)]
  change 2*R+1 ≤ ∑ j ∈ Ico 1 z,F j
  have ho : F 1 % 2 ≠ 0 := by simpa [F] using hodd
  have one : 1 ∈ Ico 1 z := by simp [z]
  have larger (j : ℕ) (hj : 0<j) (hR : j≤R) : 2≤F j := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0<2) j)).2
    have hd := pow_dvd_pow 2 hR
    obtain ⟨e,he,hn⟩ := hb
    exact double_residue B v (pow_pos (by decide) j) (hd.trans hT) (fun c => hd.trans (hc c))
      ⟨e, he, fun hx => hn ((dvd_pow_self 2 (by omega : j≠0)).trans hx)⟩
  by_cases hR : R=0
  · have h := Finset.single_le_sum (f := F) (fun i _ => Nat.zero_le (F i)) one
    omega
  · have base := larger 1 (by decide) (by omega)
    have part : F 1 + ∑ j ∈ Ioc 1 R,F j ≤ ∑ j ∈ Ico 1 z,F j := by
      rw [← Finset.sum_insert (by simp : 1 ∉ Ioc 1 R)]
      apply Finset.sum_le_sum_of_subset
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hy
      · exact one
      · obtain ⟨_,_⟩ := Finset.mem_Ioc.mp hy
        apply Finset.mem_Ico.mpr
        dsimp [z]
        omega
    have rest : 2*(R-1) ≤ ∑ j ∈ Ioc 1 R,F j := by
      calc
        _ = ∑ _j ∈ Ioc 1 R, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨ha,hb'⟩ := Finset.mem_Ioc.mp hj
          exact larger j (by omega) hb'
    omega

end BinaryTower


namespace BinaryTower
open Finset

theorem exceptional_two {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {R : ℕ} (hT : 2^R ∣ ∑ e ∈ B,v e)
    (hc : ∀ c : κ, 2^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hb : ∃ e ∈ B, ¬2 ∣ v e) :
    Nat.multinomial B (fun e => 2*v e) ≡ Nat.multinomial B v [MOD 2^(2*(R+1))] := by
  by_cases h : ((∑ e ∈ B,v e%2)/2)%2=0
  · have hu := dyadic_good B v h
    have hv := off_mod B v Nat.prime_two hT hc hb
    rw [show 2*(R+1)=2*R+2 by omega]
    exact scale_lift B v Nat.prime_two hv (m:=2) hu
  · have hu := dyadic_odd B v
    have hv := dyadic_extra B v hT hc hb h
    rw [show 2*(R+1)=2*R+1+1 by omega]
    exact scale_lift B v Nat.prime_two hv (m:=1) hu

theorem scale_mod {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {p R : ℕ} (hp : p.Prime) (hT : p^R ∣ ∑ e ∈ B,v e)
    (hc : ∀ c : κ, p^R ∣ ∑ e ∈ B.filter (c ∈ ·),v e) :
    Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(2*(R+1))] := by
  apply scale_cases B v hp hT hc
  rintro rfl hb
  exact exceptional_two B v hT hc hb
end BinaryTower


/-! Ordered words on a finite set of distinct Boolean rows, by their column sums.
The coefficient extraction specializes the method used in Kauers and Koutschan's
array counts and in @0thomas's loop-allowed A172671 proof, upstream #113031. -/
namespace BinaryTower
open Finset MvPolynomial
noncomputable section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def wordCount (B : Finset (Finset κ)) (M : ℕ) (b : κ → ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin M => B).filter
    (fun f => ∀ j : κ, (Finset.univ.filter fun i => j ∈ f i).card = b j)).card

private def idx (b : κ → ℕ) : κ →₀ ℕ := Finsupp.equivFunOnFinite.symm b
private def bit (e : Finset κ) : κ →₀ ℕ := idx (fun j => if j∈e then 1 else 0)
private def row (e : Finset κ) : MvPolynomial κ ℕ := monomial (bit e) 1
private def options (B : Finset (Finset κ)) (M : ℕ) (b : κ → ℕ) :=
  (piAntidiag B M).filter fun v => ∀ c : κ, ∑ e ∈ B.filter (c ∈ ·), v e = b c

private theorem option_mem (B : Finset (Finset κ)) (v : Finset κ → ℕ) (M : ℕ) (b : κ → ℕ) :
    v ∈ options B M b ↔ (∑ e ∈ B,v e)=M ∧ (∀ e, v e≠0 → e∈B) ∧
    ∀ c : κ, (∑ e ∈ B.filter (c ∈ ·),v e)=b c := by simp [options,and_assoc]

theorem words_multinomial (B : Finset (Finset κ)) (M : ℕ) (b : κ → ℕ) :
    wordCount B M b = ∑ v ∈ options B M b, Nat.multinomial B v := by
  classical
  have hi (b' : κ→ℕ) (j : κ) : idx b' j = b' j := rfl
  have hb (e : Finset κ) (j : κ) : bit e j = if j∈e then 1 else 0 := rfl
  let H := coeff (idx b) ((∑ e ∈ B,row e)^M)
  have hc : H = wordCount B M b := by
    dsimp [H,wordCount]
    rw [Finset.sum_pow', coeff_sum, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro f _
    simp_rw [row]
    rw [←monomial_sum_one,coeff_monomial]
    have eqn : (∑ i,bit (f i))=idx b ↔
        ∀ j, (Finset.univ.filter fun i=> j∈f i).card=b j := by
      constructor
      · intro e j
        simpa only [Finsupp.finsetSum_apply,hb,hi,Finset.card_filter] using DFunLike.congr_fun e j
      · intro h
        ext j
        simpa only [Finsupp.finsetSum_apply,hb,hi,Finset.card_filter] using h j
    simp [eqn]
  rw [←hc]
  dsimp [H]
  rw [Finset.sum_pow_eq_sum_piAntidiag,coeff_sum, options, sum_filter]
  apply sum_congr rfl
  intro v _
  simp_rw [row,monomial_pow,one_pow]
  rw [←monomial_sum_one]
  have cn : (Nat.multinomial B v : MvPolynomial κ ℕ) = C (Nat.multinomial B v) := by simp
  rw [cn, coeff_C_mul, coeff_monomial]
  have eqn : (∑ e ∈ B,v e • bit e)=idx b ↔ ∀ c : κ,(∑ e ∈ B.filter (c ∈ ·),v e)=b c := by
    constructor
    · intro eqn c
      simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,hb,hi,
        mul_ite,mul_one,mul_zero,sum_filter] using DFunLike.congr_fun eqn c
    · intro eqn
      ext c
      simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,hb,hi,
        mul_ite,mul_one,mul_zero,sum_filter] using eqn c
  rw [if_congr eqn rfl rfl]
  split <;> simp

/-- General source-word tower, pending only the odd-entry dyadic arithmetic case. -/
theorem words_of_terms (B : Finset (Finset κ)) (M : ℕ) (b : κ→ℕ) {p : ℕ}
    (hp : p.Prime) (r : ℕ)
    (scale : ∀ v : Finset κ→ℕ, p^r ∣ ∑ e ∈ B, v e →
      (∀ c : κ, p^r ∣ ∑ e ∈ B.filter (c ∈ ·), v e) →
      Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(2*(r+1))]) :
    wordCount B (p^(r+1)*M) (fun c => p^(r+1)*b c) ≡
      wordCount B (p^r*M) (fun c => p^r*b c) [MOD p^(2*(r+1))] := by
  classical
  let A := options B (p^r*M) (fun c => p^r*b c)
  let H := options B (p^(r+1)*M) (fun c => p^(r+1)*b c)
  let f (v : Finset κ→ℕ) (e : Finset κ) := p*v e
  have mem (v : Finset κ→ℕ) : f v ∈ H ↔ v ∈ A := by
    dsimp [f,H,A]
    rw [option_mem,option_mem]
    simp only [← Finset.mul_sum, pow_succ', mul_assoc, Nat.mul_left_cancel_iff hp.pos,
      mul_ne_zero_iff]
    have hpos : p ≠ 0 := hp.ne_zero
    aesop
  let I := A.image f
  have incl : I ⊆ H := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact (mem v).mpr hv
  have rest : ∀ w∈H\I, ∃ e∈B, ¬p ∣ w e := by
    intro w hw
    obtain ⟨yes,no⟩ := mem_sdiff.mp hw
    by_contra! h
    have all (e : Finset κ) : p ∣ w e := by
      by_cases he : e ∈ B
      · exact h e he
      · have zero : w e=0 := by
          by_contra nz
          exact he (((option_mem _ _ _ _).mp yes).2.1 e nz)
        simp [zero]
    let v (e : Finset κ) := w e / p
    have id : f v = w := funext fun e => Nat.mul_div_cancel' (all e)
    exact no (mem_image.mpr ⟨v,(mem _).mp (id ▸ yes),id⟩)
  rw [words_multinomial,words_multinomial]
  change (∑ w ∈ H, _) ≡ ∑ v ∈ A, _ [MOD _]
  rw [←sum_sdiff incl]
  have vanish : (∑ w ∈ H\I, Nat.multinomial B w) ≡ 0 [MOD p^(2*(r+1))] := by
    apply Nat.ModEq.sum_zero
    intro w hw
    obtain ⟨sm,_,cm⟩ := (option_mem _ _ _ _).mp (mem_sdiff.mp hw).1
    exact Nat.modEq_zero_iff_dvd.mpr (off_mod B w hp (sm ▸ dvd_mul_right _ _)
      (fun c => cm c ▸ dvd_mul_right _ _) (rest w hw))
  have matched : (∑ w ∈ I,Nat.multinomial B w) ≡ ∑ v ∈ A,Nat.multinomial B v [MOD p^(2*(r+1))] := by
    dsimp [I]
    rw [sum_image (fun a _ d _ heq => funext (fun e=> Nat.eq_of_mul_eq_mul_left hp.pos (congrFun heq e)))]
    apply Nat.ModEq.sum
    intro v hv
    obtain ⟨sm,_,cm⟩ := (option_mem _ _ _ _).mp hv
    exact scale v (sm ▸ dvd_mul_right _ _) (fun c => cm c ▸ dvd_mul_right _ _)
  simpa only [zero_add] using vanish.add matched

/-- A uniform two-power gain for dilating every prescribed binary column sum. -/
theorem boolean_tower (B : Finset (Finset κ)) (M : ℕ) (b : κ→ℕ) {p : ℕ}
    (hp : p.Prime) (r : ℕ) :
    wordCount B (p^(r+1)*M) (fun c => p^(r+1)*b c) ≡
      wordCount B (p^r*M) (fun c => p^r*b c) [MOD p^(2*(r+1))] :=
  words_of_terms B M b hp r (fun v => scale_mod B v hp)

end
end BinaryTower

namespace BinaryTower
open Finset BalaUnits
private theorem chunk_even (p P h : ℕ) (hd : p ∣ P) (hm : ∀ t, 2*t=P → p ∣ t) :
    (∏ t ∈ units p P, (h*P+t)) ≡ ∏ t ∈ units p P, t [MOD 2*P^2] := by
  rw [halves hd hm, halves hd hm (fun t => t)]
  apply Nat.ModEq.prod
  intro t ht
  have ht' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  rw [Int.natCast_sub ht']
  obtain ⟨m, hm'⟩ : ∃ m : ℤ, (h : ℤ)*(h+1)=2*m := by
    rcases Int.even_or_odd (h:ℤ) with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact ⟨a*(h+1), by rw [ha]; ring⟩
    · exact ⟨(h:ℤ)*(a+1), by rw [ha]; ring⟩
  refine ⟨-m, ?_⟩
  linarith [show ((h:ℤ)*P+t)*(h*P+(P-t)) - t*(P-t) = (h*(h+1))*(P:ℤ)^2 by ring,
    congrArg (fun z : ℤ => z * (P:ℤ)^2) hm']

private theorem unit_blocks_bonus {p s : ℕ} (hp : p.Prime) (hbig : 2 < p^(s+1)) (k : ℕ) :
    unitFact p (p^(s+1)*k) ≡ (unitFact p (p^(s+1)))^k [MOD 2*(p^(s+1))^2] := by
  let P := p^(s+1)
  change unitFact p (P*k) ≡ (unitFact p P)^k [MOD 2*P^2]
  have hd : p ∣ P := by dsimp [P]; exact dvd_pow_self p (by omega)
  have hm : ∀ t, 2*t=P → p ∣ t := by
    intro t ht
    by_contra! h
    have h2 : p ∣ 2 := ((hp.dvd_mul.mp (ht ▸ hd)).resolve_right h)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    cases s with
    | zero => norm_num at hbig
    | succ s =>
      have he : P = 2^s*4 := by dsimp [P]; ring
      exact h ⟨2^s, by omega⟩
  have h0 : unitFact p P = ∏ t ∈ units p P, t := by simpa [unitFact] using chunk_shift p P 0 hd
  induction k with
  | zero => simp [unitFact, Nat.ModEq]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    unfold unitFact at ih ⊢
    rw [Finset.prod_range_add]
    apply ih.mul
    rw [mul_comm P k, chunk_shift p P k hd]
    exact (chunk_even p P k hd hm).trans (by rw [← h0]; rfl)

private theorem dyadic_product {α : Type*} (B : Finset α) (v : α → ℕ) {s : ℕ}
    (hbig : 2 < 2^(s+1)) (hdiv : ∀ e ∈ B, 2^s ∣ v e) :
    unitFact 2 (2*(∑ e ∈ B, v e)) ≡ ∏ e ∈ B, unitFact 2 (2*v e) [MOD 2^(2*(s+1)+1)] := by
  let w (e : α) := v e / 2^s
  have scale (e : α) (he : e ∈ B) : v e = 2^s*w e := (Nat.mul_div_cancel' (hdiv e he)).symm
  have scalep (e : α) (he : e ∈ B) : 2*(v e) = 2^(s+1)*w e := by rw [scale e he, pow_succ]; ring
  have sum_scale : 2*(∑ e ∈ B, v e) = 2^(s+1) * ∑ e ∈ B, w e := by
    simpa only [Finset.mul_sum] using Finset.sum_congr (s₁ := B) rfl scalep
  rw [show 2^(2*(s+1)+1) = 2*(2^(s+1))^2 by rw [pow_succ', ← pow_mul]; congr 2; omega, sum_scale]
  apply (unit_blocks_bonus Nat.prime_two hbig _).trans
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Nat.ModEq.prod
  intro e he
  rw [scalep e he]
  exact (unit_blocks_bonus Nat.prime_two hbig _).symm

private theorem dyadic_next {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {R : ℕ} (hT : 2^R ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, 2^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hb : ∃ e ∈ B, ¬2 ∣ v e) (hr : 0 < R) (K : ℕ) (hk : K ≤ 2 ∨ (K ≤ 3 ∧ ((∑ e ∈ B, v e % 2)/2)%2 ≠ 0)) :
    2^(K+2*(R-1)+1) ∣ Nat.multinomial B v := by
  classical
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.multinomial_pos B v).ne').mpr
  let z := Nat.log 2 (∑ e ∈ B, v e) + R + 2
  let F (j : ℕ) := (∑ e ∈ B,v e % 2^j)/2^j
  rw [levels B v Nat.prime_two (z := z) (by dsimp [z]; omega)]
  change K+2*(R-1)+1 ≤ ∑ j ∈ Ico 1 z,F j
  have one : 1 ∈ Ico 1 z := by simp [z]
  have larger (j : ℕ) (hj : 0<j) (hR : j≤R) : 2≤F j := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0<2) j)).2
    have hd := pow_dvd_pow 2 hR
    obtain ⟨e,he,hn⟩ := hb
    exact double_residue B v (pow_pos (by decide) j) (hd.trans hT) (fun c => hd.trans (hc c))
      ⟨e, he, fun hx => hn ((dvd_pow_self 2 (by omega : j≠0)).trans hx)⟩
  have base := larger 1 (by decide) hr
  have first : K ≤ F 1 := by
    rcases hk with hk | ⟨hk, ho⟩
    · omega
    · have h' : F 1 % 2 ≠ 0 := by simpa [F] using ho
      omega
  have last : 1 ≤ F (R+1) := by
    have a := (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) R)).mp (larger R hr le_rfl)
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) (R+1))).mpr
    simp only [one_mul, pow_succ']
    apply a.trans
    apply Finset.sum_le_sum
    intro e he
    conv_lhs => rw [← Nat.mod_mod_of_dvd (v e) (show 2^R ∣ 2 * 2^R from dvd_mul_left _ _)]
    exact Nat.mod_le _ _
  have part : F (R+1) + (F 1 + ∑ j ∈ Ioc 1 R,F j) ≤ ∑ j ∈ Ico 1 z,F j := by
    rw [←Finset.sum_insert (by simp : 1 ∉ Ioc 1 R),
      ←Finset.sum_insert (show R+1 ∉ insert 1 (Ioc 1 R) by simp; omega)]
    apply Finset.sum_le_sum_of_subset
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Ico] at hj ⊢
    dsimp [z]
    omega
  have rest : 2*(R-1) ≤ ∑ j ∈ Ioc 1 R,F j := by
    calc
      _ = ∑ _j ∈ Ioc 1 R, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        larger j (by have := (Finset.mem_Ioc.mp hj).1; omega) (Finset.mem_Ioc.mp hj).2
  omega

end BinaryTower

namespace BinaryTower
open Finset BalaUnits
private theorem scale_dyadic {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {R : ℕ} (hr : 0 < R) (hT : 2^R ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, 2^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    : Nat.multinomial B (fun e => 2*v e) ≡ Nat.multinomial B v [MOD 2^(2*(R+1)+1)] := by
  let C := (Iic (R+1)).filter fun j => ∀ e ∈ B, 2^j ∣ v e
  have hn : C.Nonempty := ⟨0, by simp [C]⟩
  let s := C.max' hn
  have hs : s ∈ C := C.max'_mem hn
  have hs0 := (Finset.mem_filter.mp hs).2
  have above (j : ℕ) (hjs : s < j) (hj : j ≤ R+1) : ∃ e ∈ B, ¬2^j ∣ v e := by
    by_contra! h
    have hm : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hj, h⟩
    have := C.le_max' j hm
    omega
  by_cases hbig : 2 < 2^(s+1)
  · have hval := margin_valuation B v (s := s) Nat.prime_two hT hc (fun j hj h => above j hj (by omega))
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.multinomial_pos B v).ne').mpr hval
    exact (scale_lift B v Nat.prime_two hd (dyadic_product B v hbig hs0)).of_dvd
      (pow_dvd_pow 2 (by omega))

  · have hsZ : s = 0 := by
      by_contra! hz
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ s+1 by omega)
      norm_num at this
      omega
    have hb : ∃ e ∈ B, ¬2 ∣ v e := by simpa using above 1 (by omega) (by omega)
    by_cases h : ((∑ e ∈ B, v e%2)/2)%2=0
    · have hval := dyadic_next B v hT hc hb hr 2 (Or.inl le_rfl)
      convert scale_lift B v Nat.prime_two hval (m:=2) (dyadic_good B v h) using 2; omega
    · have hval := dyadic_next B v hT hc hb hr 3 (Or.inr ⟨le_rfl,h⟩)
      convert scale_lift B v Nat.prime_two hval (m:=1) (dyadic_odd B v) using 2; omega

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
theorem boolean_dyadic_next (B : Finset (Finset κ)) (M : ℕ) (b : κ→ℕ) (r : ℕ) (hr : 0 < r) :
    wordCount B (2^(r+1)*M) (fun c => 2^(r+1)*b c) ≡
      wordCount B (2^r*M) (fun c => 2^r*b c) [MOD 2^(2*(r+1)+1)] := by
  let p := 2
  have hp : p.Prime := Nat.prime_two
  classical
  let A := options B (p^r*M) (fun c => p^r*b c)
  let H := options B (p^(r+1)*M) (fun c => p^(r+1)*b c)
  let f (v : Finset κ→ℕ) (e : Finset κ) := p*v e
  have mem (v : Finset κ→ℕ) : f v ∈ H ↔ v ∈ A := by
    dsimp [f,H,A]
    rw [option_mem,option_mem]
    simp only [← Finset.mul_sum, pow_succ', mul_assoc, Nat.mul_left_cancel_iff hp.pos,
      mul_ne_zero_iff]
    have hpos : p ≠ 0 := hp.ne_zero
    aesop
  let I := A.image f
  have incl : I ⊆ H := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact (mem v).mpr hv
  have rest : ∀ w∈H\I, ∃ e∈B, ¬p ∣ w e := by
    intro w hw
    obtain ⟨yes,no⟩ := mem_sdiff.mp hw
    by_contra! h
    have all (e : Finset κ) : p ∣ w e := by
      by_cases he : e ∈ B
      · exact h e he
      · have zero : w e=0 := by
          by_contra nz
          exact he (((option_mem _ _ _ _).mp yes).2.1 e nz)
        simp [zero]
    let v (e : Finset κ) := w e / p
    have id : f v = w := funext fun e => Nat.mul_div_cancel' (all e)
    exact no (mem_image.mpr ⟨v,(mem _).mp (id ▸ yes),id⟩)
  rw [words_multinomial,words_multinomial]
  change (∑ w ∈ H, _) ≡ ∑ v ∈ A, _ [MOD _]
  rw [←sum_sdiff incl]
  have vanish : (∑ w ∈ H\I, Nat.multinomial B w) ≡ 0 [MOD p^(2*(r+1)+1)] := by
    apply Nat.ModEq.sum_zero
    intro w hw
    obtain ⟨sm,_,cm⟩ := (option_mem _ _ _ _).mp (mem_sdiff.mp hw).1
    have h1 := dyadic_next B w (R:=r+1) (sm ▸ dvd_mul_right _ _)
      (fun c => cm c ▸ dvd_mul_right _ _) (rest w hw) (by omega) 2 (Or.inl le_rfl)
    apply Nat.modEq_zero_iff_dvd.mpr
    convert h1 using 2; dsimp [p]; omega
  have matched : (∑ w ∈ I,Nat.multinomial B w) ≡ ∑ v ∈ A,Nat.multinomial B v [MOD p^(2*(r+1)+1)] := by
    dsimp [I]
    rw [sum_image (fun a _ d _ heq => funext (fun e=> Nat.eq_of_mul_eq_mul_left hp.pos (congrFun heq e)))]
    apply Nat.ModEq.sum
    intro v hv
    obtain ⟨sm,_,cm⟩ := (option_mem _ _ _ _).mp hv
    exact scale_dyadic B v hr (sm ▸ dvd_mul_right _ _) (fun c => cm c ▸ dvd_mul_right _ _)
  simpa only [zero_add] using vanish.add matched


end BinaryTower

/-! To construct an attaining alphabet, each equal-weight pair of subsets (L,R) gives a column. Its bits select positive tokens outside L and negative tokens in R. Pairwise exchanges and the recursive equal-weight bag determine all admissible multiplicities. -/


namespace BinaryTower.Bags
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def weight (w : α → ℕ) (s : Finset α) := ∑ i ∈ s, w i
abbrev Coord (w : α → ℕ) :=
  {s : Finset α × Finset α // weight w s.1 = weight w s.2}

def row (w : α → ℕ) : Bool × α → Finset (Coord w)
  | (false,i) => univ.filter fun s => i ∉ s.1.1
  | (true,i) => univ.filter fun s => i ∈ s.1.2

def base (w : α → ℕ) : Coord w := ⟨(∅,∅),rfl⟩
def swap (w : α → ℕ) (i : α) : Coord w := ⟨({i},{i}),rfl⟩

theorem row_inj (w : α → ℕ) : Function.Injective (row w) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  cases b <;> cases c
  · have h' := congrArg (fun s => swap w i ∈ s) h
    have hij : j=i := by simpa [row,swap] using h'.symm
    simp [hij]
  · have h' := congrArg (fun s => base w ∈ s) h
    simp [row,base] at h'
  · have h' := congrArg (fun s => base w ∈ s) h
    simp [row,base] at h'
  · have h' := congrArg (fun s => swap w i ∈ s) h
    have hij : j=i := by simpa [row,swap] using h'.symm
    simp [hij]

def alphabet (w : α → ℕ) : Finset (Finset (Coord w)) := univ.image (row w)

theorem column_sum (w : α → ℕ) (v : Finset (Coord w) → ℕ) (c : Coord w) :
    (∑ e ∈ (alphabet w).filter (c ∈ ·),v e) =
    (∑ i ∈ univ \ c.1.1, v (row w (false,i))) + (∑ i ∈ c.1.2, v (row w (true,i))) := by
  rw [Finset.sum_filter, alphabet, Finset.sum_image ((row_inj w).injOn), Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [row, mem_filter, mem_univ, true_and]
  rw [←Finset.sum_filter, ←Finset.sum_filter]
  simp only [filter_mem_eq_inter,univ_inter]
  have h : (univ.filter (fun t => t ∉ c.1.1)) = univ \ c.1.1 := by ext; simp
  rw [h,add_comm]

/-- All columns have the given constant margin precisely when the two copies of every
token agree, the left bag has this margin, and every equal-weight subset exchange holds. -/
theorem margins_iff (w : α → ℕ) (v : Finset (Coord w) → ℕ) (q : ℕ) :
    (∀ c : Coord w, (∑ e ∈ (alphabet w).filter (c ∈ ·), v e) = q) ↔
    (∑ i, v (row w (false,i))) = q ∧
    (∀ i, v (row w (true,i)) = v (row w (false,i))) ∧
    (∀ (L R : Finset α), weight w L = weight w R →
      (∑ i ∈ L, v (row w (false,i))) = ∑ i ∈ R, v (row w (false,i))) := by
  simp_rw [column_sum]
  let f (i : α) := v (row w (false,i))
  let g (i : α) := v (row w (true,i))
  constructor
  · intro h
    have hb : (∑ i, f i) = q := by simpa [base,f] using h (base w)
    have eq (L R : Finset α) (hw : weight w L = weight w R) :
        (∑ i ∈ L, f i) = ∑ i ∈ R, g i := by
      have hh := h (⟨(L,R),hw⟩ : Coord w)
      change (∑ i ∈ univ \ L,f i) + (∑ i ∈ R,g i) = q at hh
      have all := Finset.sum_sdiff (Finset.subset_univ L) (f:=f)
      omega
    have pair (i : α) : g i=f i := by simpa using (eq {i} {i} rfl).symm
    exact ⟨hb,pair,fun L R hw => (eq L R hw).trans (Finset.sum_congr rfl (fun i _ => pair i))⟩
  · rintro ⟨hb,hpair,hex⟩ c
    rw [Finset.sum_congr rfl (fun i (_ : i∈c.1.2) => hpair i),
      ← hex c.1.1 c.1.2 c.2, Finset.sum_sdiff (Finset.subset_univ _)]
    exact hb

end BinaryTower.Bags


namespace BinaryTower.Bags
open Finset

def rigid {α : Type*} [DecidableEq α] (w : α → ℕ) (a : α) :=
  ∀ f : α → ℕ, (∀ L R : Finset α, weight w L = weight w R → weight f L = weight f R) →
    ∀ i, f i = f a * w i

structure Packet (p r : ℕ) where
  α : Type
  [ft : Fintype α]
  [de : DecidableEq α]
  w : α → ℕ
  a : α
  wa : w a = 1
  total : (∑ i, w i) = p^r
  det : rigid w a
  remSum : ∀ j : ℕ, 0 < j → (∑ i, w i % p^j) = p^(min r j)

attribute [instance] Packet.ft Packet.de

private def initial {p : ℕ} (hp : p.Prime) : Packet p 1 where
  α := Fin p
  w := fun _ => 1
  a := ⟨0,hp.pos⟩
  wa := rfl
  total := by simp
  det := by
    intro f h i
    simpa [weight] using h {i} {⟨0,hp.pos⟩} (by simp [weight])
  remSum := by
    intro j hj
    have hh : 1 < p^j := Nat.one_lt_pow (by omega) hp.one_lt
    simp [Nat.mod_eq_of_lt hh, min_eq_left (by omega : 1 ≤ j)]

private def extended {p r : ℕ} (hp : p.Prime) (s : Packet p r) : Packet p (r+1) where
  α := s.α ⊕ Fin (p-1)
  w := Sum.elim s.w (fun _ => p^r)
  a := .inl s.a
  wa := s.wa
  total := by
    rw [Fintype.sum_sumElim, s.total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ]
    have h := hp.pos
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    simp; ring
  det := by
    intro f h
    have old (i : s.α) : f (Sum.inl i) = f (Sum.inl s.a) * s.w i := by
      apply s.det (fun i => f (Sum.inl i)) _ i
      intro L R he
      have hh := h (L.map Function.Embedding.inl) (R.map Function.Embedding.inl)
      simpa [weight] using hh (by simpa [weight] using he)
    intro i
    cases i with
    | inl i => exact old i
    | inr j =>
      have he := h (univ.map Function.Embedding.inl) {Sum.inr j} (by simpa [weight] using s.total)
      have hg : f (Sum.inr j) = ∑ i, f (Sum.inl i) := by simpa [weight] using he.symm
      calc
        f (Sum.inr j) = ∑ i, f (Sum.inl i) := hg
        _ = ∑ i, f (Sum.inl s.a) * s.w i := Finset.sum_congr rfl (fun i _ => old i)
        _ = _ := by rw [← Finset.mul_sum, s.total]; rfl
  remSum := by
    intro j hj
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr, Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul,s.remSum j hj]
    by_cases h : j ≤ r
    · rw [min_eq_right h, min_eq_right (by omega : j ≤ r+1),
        Nat.mod_eq_zero_of_dvd (pow_dvd_pow p h)]
      simp
    · have h' : p^r < p^j := Nat.pow_lt_pow_right hp.one_lt (by omega)
      rw [min_eq_left (by omega : r ≤ j), min_eq_left (by omega : r+1 ≤ j),Nat.mod_eq_of_lt h',pow_succ]
      have h0 := hp.pos
      obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      simp; ring

def packet {p : ℕ} (hp : p.Prime) : (r : ℕ) → Packet p (r+1)
  | 0 => initial hp
  | r+1 => extended hp (packet hp r)
end BinaryTower.Bags

namespace BinaryTower.Bags
open Finset
noncomputable section

variable {p r : ℕ}

private def options' {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Finset (Finset κ)) (M q : ℕ) :=
  (piAntidiag B M).filter fun v => ∀ c : κ, ∑ e ∈ B.filter (c ∈ ·), v e = q

private theorem omem {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Finset (Finset κ)) (M q : ℕ)
    (v : Finset κ → ℕ) : v ∈ options' B M q ↔ (∑ e ∈ B,v e)=M ∧ (∀ e, v e≠0 → e∈B) ∧
    ∀ c : κ, (∑ e ∈ B.filter (c ∈ ·),v e)=q := by simp [options',and_assoc]

private def actual (s : Packet p r) (e : Finset (Coord s.w)) : ℕ := by
  classical
  letI : Nonempty (Bool × s.α) := ⟨(false,s.a)⟩
  exact if e ∈ alphabet s.w then s.w (Function.invFun (row s.w) e).2 else 0

private theorem actual_row (s : Packet p r) (k : Bool × s.α) : actual s (row s.w k)=s.w k.2 := by
  classical
  let : Nonempty (Bool × s.α) := ⟨(false,s.a)⟩
  simp [actual,alphabet,Function.leftInverse_invFun (row_inj s.w) k]

private theorem sum_alphabet (s : Packet p r) (f : ℕ→ℕ) :
    (∑ e ∈ alphabet s.w, f (actual s e)) = 2 * ∑ i, f (s.w i) := by
  rw [alphabet,Finset.sum_image (row_inj s.w).injOn,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [actual_row, two_mul]

private theorem high_mem (s : Packet p r) : actual s ∈ options' (alphabet s.w) (p^r*2) (p^r) := by
  rw [omem]
  refine ⟨?_, ?_, (margins_iff s.w (actual s) _).mpr ?_⟩
  · simpa only [id_eq,s.total,mul_comm 2] using sum_alphabet s id
  · intro e ne; by_contra h; simp [actual,h] at ne
  · simp only [actual_row,s.total]
    exact ⟨trivial,(fun _ => trivial),fun _ _ h => h⟩

private theorem forced (s : Packet p r) {M q : ℕ} (v : Finset (Coord s.w) → ℕ)
    (hv : v ∈ options' (alphabet s.w) M q) :
    ∃ d : ℕ, q = d * p^r ∧ ∀ e, v e = d * actual s e := by
  obtain ⟨_,supp,mar⟩ := (omem _ _ _ _).mp hv
  obtain ⟨tot,twin,hh⟩ := (margins_iff _ _ _).mp mar
  let d := v (row s.w (false,s.a))
  have one (i : s.α) : v (row s.w (false,i)) = d * s.w i := s.det _ hh i
  refine ⟨d, ?_,?_⟩
  · calc
      q = ∑ i, v (row s.w (false,i)) := tot.symm
      _ = ∑ i, d * s.w i := Finset.sum_congr rfl fun i _ => one i
      _ = d * p^r := by rw [←Finset.mul_sum,s.total]
  · intro e
    by_cases he : e ∈ alphabet s.w
    · obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp he
      rw [actual_row]
      cases b
      · exact one i
      · exact (twin i).trans (one i)
    · have vz : v e=0 := by by_contra h; exact he (supp e h)
      simp [actual,he,vz]

theorem high (hp : p.Prime) (s : Packet p r) :
    wordCount (alphabet s.w) (p^r*2) (fun _ => p^r) = Nat.multinomial (alphabet s.w) (actual s) := by
  rw [words_multinomial]
  change (∑ v ∈ options' _ _ _, _) = _
  apply Finset.sum_eq_single (actual s)
  · intro v hv hne
    obtain ⟨d, hd,he⟩ := forced s v hv
    have hd1 : d = 1 := by
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r) (by simpa using hd.symm :
        d*p^r = 1*p^r)
    exact False.elim (hne (funext fun e => by simpa [hd1] using he e))
  · intro h
    exact False.elim (h (high_mem _))

theorem low {k : ℕ} (hp : p.Prime) (s : Packet p (k+1)) :
    wordCount (alphabet s.w) (p^k*2) (fun _ => p^k) = 0 := by
  rw [words_multinomial]
  change (∑ v ∈ options' _ _ _, _) = 0
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨d, hd,_⟩ := forced s v hv
  have hn : d ≠ 0 := by intro hz; simp only [hz,zero_mul] at hd; exact (pow_ne_zero k hp.ne_zero) hd
  have hL := Nat.le_mul_of_pos_left (p^(k+1)) (Nat.pos_of_ne_zero hn)
  have hlt : p^k < p^(k+1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
  omega

end
end BinaryTower.Bags

namespace BinaryTower.Bags
open Finset
noncomputable section
variable {p r : ℕ}

theorem profile_order (hp : p.Prime) (s : Packet p r) :
    (Nat.multinomial (alphabet s.w) (actual s)).factorization p = 2*r + (if p=2 then 1 else 0) := by
  let T := ∑ e ∈ alphabet s.w, actual s e
  let z := Nat.log p T + r + 3
  rw [levels _ _ hp (z:=z) (by change Nat.log p T < z; dsimp [z]; omega)]
  let F (j : ℕ) := (∑ e ∈ alphabet s.w, actual s e % p^j) / p^j
  have Fval (j : ℕ) (hj : 0 < j) : F j = (2*p^(min r j))/p^j := by
    change (∑ e ∈ alphabet s.w, _)/_ = _
    rw [sum_alphabet s (fun k=>k%p^j),s.remSum j hj]
  have early (j : ℕ) (hj : 0<j) (hr : j≤r) : F j = 2 := by
    rw [Fval j hj,min_eq_right hr,Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  have mid : F (r+1) = if p=2 then 1 else 0 := by
    rw [Fval _ (by omega),min_eq_left (by omega : r ≤ r+1),pow_succ]
    by_cases h : p=2
    · subst p
      rw [if_pos rfl, mul_comm (2^r), Nat.div_self (by positivity)]
    · have h2 := hp.two_le
      rw [if_neg h, Nat.div_eq_of_lt]
      rw [mul_comm (p^r)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _)
  have late (j : ℕ) (hj : r+1<j) : F j = 0 := by
    rw [Fval j (by omega),min_eq_left (by omega : r ≤ j), Nat.div_eq_of_lt]
    calc
      2*p^r ≤ p*p^r := Nat.mul_le_mul_right _ hp.two_le
      _ = p^(r+1) := (pow_succ' _ _).symm
      _ < p^j := Nat.pow_lt_pow_right hp.one_lt hj
  change (∑ j ∈ Ico 1 z,F j) = _
  have hsub : insert (r+1) (Icc 1 r) ⊆ Ico 1 z := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ico] at hj ⊢
    dsimp [z]; omega
  rw [← Finset.sum_subset (f:=F) hsub (by
    intro j hj h
    simp only [not_or,Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ico] at hj h
    exact late j (by omega))]
  rw [Finset.sum_insert (by simp),mid, Finset.sum_congr rfl
      (fun j (hj : j ∈ Icc 1 r) => early j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)]
  simp [Nat.mul_comm,Nat.add_comm]

/-- Each alphabet witnesses failure of the next exponent, except at the first dyadic
stage where the simpler one-column binomial example gives the sharp exponent. -/
theorem attain_witness {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (B : Finset (Finset κ)),
      ¬ wordCount B (p^(k+1)*2) (fun _ => p^(k+1)) ≡
        wordCount B (p^k*2) (fun _ => p^k) [MOD p^(2*(k+1)+(if p=2 then 1 else 0)+1)] := by
  let s := packet hp k
  refine ⟨Coord s.w,inferInstance,inferInstance,alphabet s.w,?_⟩
  rw [high hp s, low hp s,Nat.modEq_zero_iff_dvd,
    hp.pow_dvd_iff_le_factorization (Nat.multinomial_pos _ _).ne',profile_order hp s]
  omega

end
end BinaryTower.Bags
namespace BinaryTower
open Finset

def bestExponent (p k : ℕ) := 2*(k+1) + if p=2 ∧ 0<k then 1 else 0

/-- The largest universally valid exponent, with depth k+1. A support and
dimension may depend on p and k. -/
theorem exact_modulus {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (B : Finset (Finset κ)) (M : ℕ) (b : κ→ℕ),
      wordCount B (p^(k+1)*M) (fun c => p^(k+1)*b c) ≡
        wordCount B (p^k*M) (fun c => p^k*b c) [MOD p^e]) ↔ e ≤ bestExponent p k := by
  constructor
  · intro all
    by_contra! he
    have hd : p^(bestExponent p k + 1) ∣ p^e := pow_dvd_pow p (by omega)
    by_cases edge : p=2 ∧ k=0
    · obtain ⟨rfl,rfl⟩ := edge
      have h := (all Unit (univ : Finset (Finset Unit)) 2 (fun _ => 1)).of_dvd hd
      have bad : ¬wordCount (univ : Finset (Finset Unit)) 4 (fun _ => 2) ≡
              wordCount (univ : Finset (Finset Unit)) 2 (fun _ => 1) [MOD 8] := by decide +kernel
      exact bad h
    · obtain ⟨κ,hf,heq,B,hB⟩ := Bags.attain_witness hp k
      let : Fintype κ := hf
      let : DecidableEq κ := heq
      apply hB
      have h := (all κ B 2 (fun _ => 1)).of_dvd hd
      have cond : (p=2 ∧ 0<k) ↔ p=2 := by omega
      simpa only [bestExponent, if_congr cond rfl rfl, Nat.mul_one] using h
  · intro he κ _ _ B M b
    apply Nat.ModEq.of_dvd (pow_dvd_pow p he)
    by_cases h : p=2 ∧ 0<k
    · obtain ⟨rfl,hk⟩ := h
      simpa [bestExponent,hk] using boolean_dyadic_next B M b k hk
    · simpa only [bestExponent,if_neg h,Nat.add_zero] using boolean_tower B M b hp k

end BinaryTower
