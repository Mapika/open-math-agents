import Mathlib

/-!
STATUS: PARTIAL

MathOverflow 409517, posed by user231922 on 27 November 2021:
"if $m$ is prime, then $b(n,m)$ is always positive".
https://mathoverflow.net/questions/409517

This file proves the complete prime-base conjecture and the repunit equality
criterion proposed by Maciej Ulas in the source comments. The separate composite-base
conjecture remains open here. Lucas's theorem permits summation over each base-p
digit independently. Each alternating digit sum acts on polynomials with
nonnegative coefficients. Adjacent terms can be paired into forward differences.
Those differences again have nonnegative coefficients.

The dated literature search and independent review are in TARGETS.md. The OEIS
entry A329369 credits Ehrenborg and Steingrímsson for the binary enumeration.
-/

namespace PrimeDigitTransform
open Finset

def weight (p n : ℕ) := (p.digits n).sum

private def digitProduct : List ℕ → ℤ
  | [] => 1
  | i :: xs => (1 + (i + xs.sum : ℕ)) * digitProduct xs

def a (p n : ℕ) := digitProduct (p.digits n)

private theorem weight_step {p : ℕ} (hp : 1 < p) (n : ℕ) :
    weight p n = n % p + weight p (n / p) := by
  by_cases hn : n = 0
  · simp [hn, weight]
  · simp [weight, Nat.digits_eq_cons_digits_div hp hn]

private theorem a_step {p : ℕ} (hp : 1 < p) (n : ℕ) :
    a p n = (1 + (weight p n : ℤ)) * a p (n / p) := by
  by_cases hn : n = 0
  · simp [hn, a, weight, digitProduct]
  · simp [a, weight, Nat.digits_eq_cons_digits_div hp hn, digitProduct]

private def term (p n k : ℕ) (f : ℕ → ℤ) : ℤ :=
  if p ∣ n.choose k then 0 else
    (-1 : ℤ) ^ (weight p n + weight p k) * a p k * f (weight p k)

private def transform (p n : ℕ) (f : ℕ → ℤ) := ∑ k ∈ range (n+1), term p n k f

/-- The exponent of -1 is the signed integer difference of digit sums. -/
def b (p n : ℕ) : ℤ := ∑ k ∈ range (n+1),
  if p ∣ n.choose k then 0 else
    (if Even ((weight p n : ℤ) - weight p k) then 1 else -1) * a p k

private theorem parity_sign (u v : ℕ) :
    (if Even ((u : ℤ) - v) then (1 : ℤ) else -1) = (-1 : ℤ)^(u+v) := by
  rw [neg_one_pow_eq_ite]
  congr 1
  simp [Int.even_iff, Nat.even_iff]
  omega

private theorem b_eq_transform (p n : ℕ) : b p n = transform p n (fun _ => 1) := by
  simp [b, transform, term, parity_sign]

private inductive PosPoly : (ℕ → ℤ) → Prop
  | const (c : ℕ) : PosPoly (fun _ => (c : ℤ))
  | var : PosPoly (fun x => (x : ℤ))
  | add {f g} : PosPoly f → PosPoly g → PosPoly (fun x => f x + g x)
  | mul {f g} : PosPoly f → PosPoly g → PosPoly (fun x => f x * g x)

private theorem PosPoly.nonneg {f : ℕ → ℤ} (h : PosPoly f) (x : ℕ) : 0 ≤ f x := by
  induction h with
  | const => positivity
  | var => positivity
  | add _ _ ih jh => exact add_nonneg ih jh
  | mul _ _ ih jh => exact mul_nonneg ih jh

private theorem PosPoly.shift {f : ℕ → ℤ} (h : PosPoly f) (i : ℕ) :
    PosPoly (fun x => f (x+i)) := by
  induction h with
  | const c => exact .const c
  | var => simpa using PosPoly.var.add (.const i)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

private theorem PosPoly.diff {f : ℕ → ℤ} (h : PosPoly f) :
    PosPoly (fun x => f (x+1)-f x) := by
  induction h with
  | const c => simpa using PosPoly.const 0
  | var => simpa using PosPoly.const 1
  | add hf hg ih jh =>
    convert ih.add jh using 1
    ext x
    dsimp
    ring
  | mul hf hg ih jh =>
    convert (ih.mul (hg.shift 1)).add (hf.mul jh) using 1
    ext x
    dsimp
    ring

private def alt (d : ℕ) (f : ℕ → ℤ) (x : ℕ) :=
  ∑ j ∈ range (d+1), (-1 : ℤ)^(d+j) * f (x+j)

private theorem alt_succ (d : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    alt (d+1) f x = f (x+(d+1))-alt d f x := by
  rw [alt, sum_range_succ, alt]
  simp only [show d+1+(d+1) = 2*(d+1) by omega, pow_mul]
  norm_num
  simp only [show ∀ j, d+1+j = d+j+1 by omega, pow_succ, mul_neg_one, neg_mul,
    sum_neg_distrib]
  ring

private theorem alt_nonneg {f : ℕ → ℤ} (hf : PosPoly f) (d : ℕ) : PosPoly (alt d f) := by
  induction d using Nat.twoStepInduction with
  | zero =>
    convert hf using 1
    ext x
    simp [alt]
  | one =>
    convert hf.diff using 1
    ext x
    rw [show 1 = 0+1 by rfl, alt_succ]
    simp [alt]
  | more d ih _ =>
    convert ((hf.diff.shift (d+1)).add ih) using 1
    ext x
    rw [alt_succ, alt_succ]
    rw [show x + (d+1) + 1 = x+(d+1+1) by omega]
    ring

private theorem positive_step {f : ℕ → ℤ} (hf : PosPoly f) (h0 : 0 < f 0) (d : ℕ) :
    0 < alt d (fun x => (1+(x:ℤ))*f x) 0 := by
  let g := fun x : ℕ => (1+(x:ℤ))*f x
  have hg : PosPoly g := ((PosPoly.const 1).add PosPoly.var).mul hf
  induction d using Nat.twoStepInduction with
  | zero => simpa [alt] using h0
  | one =>
    have hh := hf.diff.nonneg 0
    change 0 ≤ f 1 - f 0 at hh
    rw [show 1 = 0+1 by rfl, alt_succ]
    simp [alt]
    omega
  | more d ih _ =>
    have hh := hg.diff.nonneg (d+1)
    change 0 ≤ g (d+1+1)-g (d+1) at hh
    change 0 < alt (d+1+1) g 0
    change 0 < alt d g 0 at ih
    rw [alt_succ, alt_succ]
    simp only [zero_add]
    omega

private theorem blocks (f : ℕ → ℤ) (p t : ℕ) :
    ∑ k ∈ range (t*p), f k = ∑ u ∈ range t, ∑ j ∈ range p, f (u*p+j) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem support {p n k : ℕ} (hp : p.Prime) :
    p ∣ n.choose k ↔ n % p < k % p ∨ p ∣ (n/p).choose (k/p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff (dvd_refl p), hp.dvd_mul]
  by_cases h : n%p < k%p
  · simp [h, Nat.choose_eq_zero_of_lt h]
  · have hc := Nat.Prime.coprime_choose_of_lt hp (Nat.mod_lt n hp.pos) (by omega : k%p ≤ n%p)
    simp [h, (Nat.Prime.coprime_iff_not_dvd hp).mp hc]


private theorem reduce {p : ℕ} (hp : p.Prime) (n : ℕ) (f : ℕ → ℤ) :
    transform p n f = transform p (n/p)
      (alt (n%p) (fun x => (1+(x:ℤ))*f x)) := by
  unfold transform
  have hn := Nat.lt_mul_div_succ n hp.pos
  rw [Nat.mul_comm p] at hn
  have pad : ∑ k ∈ range (n+1), term p n k f =
      ∑ k ∈ range ((n/p+1)*p), term p n k f := by
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    simp [term, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  rw [pad, blocks]
  apply sum_congr rfl
  intro u _
  have dlt := Nat.mod_lt n hp.pos
  have divmod (j : ℕ) (hj : j < p) :
       (u*p+j)/p = u ∧ (u*p+j)%p = j := by
    rw [Nat.mul_comm u p, Nat.mul_add_div hp.pos, Nat.mul_add_mod,
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]
    exact ⟨rfl,rfl⟩
  have cut : ∑ j ∈ range (n%p+1), term p n (u*p+j) f =
      ∑ j ∈ range p, term p n (u*p+j) f := by
    apply sum_subset (range_mono (by omega))
    intro j hj hj'
    simp only [mem_range] at hj hj'
    have hdvd : p ∣ n.choose (u*p+j) := (support hp).mpr
      (Or.inl (by rw [(divmod j hj).2]; omega))
    simp [term, hdvd]
  rw [← cut]
  by_cases ht : p ∣ (n/p).choose u
  · have hz (j) (hj : j ∈ range (n%p+1)) : term p n (u*p+j) f = 0 := by
      have hj' := mem_range.mp hj
      have hdvd : p ∣ n.choose (u*p+j) := (support hp).mpr
        (Or.inr (by simpa only [(divmod j (by omega)).1] using ht))
      simp [term, hdvd]
    rw [sum_eq_zero hz]
    simp [term, ht]
  · simp only [term, ht, if_false, alt, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨hdiv,hmod⟩ := divmod j (by omega)
    have hnondvd : ¬ p ∣ n.choose (u*p+j) := by
      rw [support hp, hdiv, hmod]
      omega
    simp only [hnondvd, if_false]
    rw [a_step hp.one_lt (u*p+j), weight_step hp.one_lt (u*p+j), hdiv,hmod,
      weight_step hp.one_lt n]
    rw [show n%p+weight p (n/p)+(j+weight p u) =
        (weight p (n/p)+weight p u)+(n%p+j) by omega, pow_add, add_comm j (weight p u)]
    ring

private theorem pos_transform {p : ℕ} (hp : p.Prime) (n : ℕ) (f : ℕ → ℤ)
    (hf : PosPoly f) (h0 : 0 < f 0) : 0 < transform p n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn,transform,term,a,weight,digitProduct,hp.not_dvd_one] using h0
    · rw [reduce hp]
      exact ih _ (Nat.div_lt_self (by omega) hp.one_lt) _
        (alt_nonneg (((PosPoly.const 1).add PosPoly.var).mul hf) _)
        (positive_step hf h0 _)

theorem prime_base_positive (p n : ℕ) (hp : p.Prime) : 0 < b p n := by
  rw [b_eq_transform]
  exact pos_transform hp n (fun _ => 1) (PosPoly.const 1) (by decide)

private theorem alt_pair (d : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    alt (d+2) f x = alt d f x + (f (x+(d+1)+1)-f (x+(d+1))) := by
  rw [alt_succ, alt_succ]
  rw [show x+(d+1+1)=x+(d+1)+1 by omega]
  ring

private theorem digit_lower {f : ℕ → ℤ} (hf : PosPoly f) (d : ℕ) :
    f 1 ≤ alt (d+1) (fun x => (1+(x:ℤ))*f x) 0 := by
  let g := fun x : ℕ => (1+(x:ℤ))*f x
  have hg : PosPoly g := ((PosPoly.const 1).add PosPoly.var).mul hf
  have hmono (i : ℕ) : 0 ≤ f (i+1)-f i := hf.diff.nonneg i
  change f 1 ≤ alt (d+1) g 0
  induction d using Nat.twoStepInduction with
  | zero =>
    have hh : 0 ≤ f 1-f 0 := hmono 0
    rw [alt_succ]
    simp [alt,g]
    omega
  | one =>
    have hh : 0 ≤ f 2-f 1 := hmono 1
    have := hf.nonneg 0
    rw [alt_pair 0]
    simp [alt,g]
    omega
  | more d ih _ =>
    rw [alt_pair (d+1)]
    have := hg.diff.nonneg (0+(d+1+1))
    change 0 ≤ g (0+(d+1+1)+1)-g (0+(d+1+1)) at this
    omega

private theorem transform_lower {p : ℕ} (hp : p.Prime) (n : ℕ) (f : ℕ → ℤ) (hf : PosPoly f) :
    (if n = 0 then f 0 else f 1) ≤ transform p n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hzero : n = 0
    · simp [hzero, transform,term,a,weight,digitProduct,hp.not_dvd_one]
    rw [if_neg hzero, reduce hp]
    let g := alt (n%p) (fun x => (1+(x:ℤ))*f x)
    have hg : PosPoly g := alt_nonneg (((PosPoly.const 1).add PosPoly.var).mul hf) _
    apply le_trans _ (ih _ (Nat.div_lt_self (by omega) hp.one_lt) g hg)
    by_cases hd : n%p = 0
    · have hq : n/p ≠ 0 := by
        intro heq
        have := Nat.div_add_mod n p
        simp [heq,hd] at this
        omega
      simp [hq,g,hd,alt]
      have := hf.nonneg 1
      omega
    · obtain ⟨d,hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd
      have ha : f 1 ≤ g 0 := by simpa only [g,hd'] using digit_lower hf d
      have hm := hg.diff.nonneg 0
      change 0 ≤ g 1 - g 0 at hm
      split <;> omega

private theorem alt_linear_min (d : ℕ) :
    2 ≤ alt (d+2) (fun x => 1+(x:ℤ)) 0 := by
  induction d using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more d ih _ =>
    rw [alt_pair (d+2)]
    push_cast
    linarith

private theorem b_digit_one {p : ℕ} (hp : p.Prime) (n : ℕ) (hd : n%p = 1) :
    b p n = b p (n/p) := by
  rw [b_eq_transform, reduce hp, hd, b_eq_transform]
  congr 1
  ext x
  rw [show 1 = 0+1 by rfl, alt_succ]
  simp [alt]

private theorem b_digit_zero {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≠ 0)
    (hd : n%p = 0) : 1 < b p n := by
  have hq : n/p ≠ 0 := by
    intro heq
    have := Nat.div_add_mod n p
    simp [heq,hd] at this
    omega
  rw [b_eq_transform, reduce hp, hd]
  have hg : alt 0 (fun x : ℕ => (1+(x:ℤ))*1) = fun x : ℕ => 1+(x:ℤ) := by
    ext x
    simp [alt]
  rw [hg]
  have := transform_lower hp (n/p) _ ((PosPoly.const 1).add PosPoly.var)
  simp [hq] at this
  omega

private theorem b_digit_large {p : ℕ} (hp : p.Prime) (n : ℕ) (hd : 2 ≤ n%p) :
    1 < b p n := by
  rw [b_eq_transform, reduce hp]
  simp only [mul_one]
  let g := alt (n%p) (fun x => 1+(x:ℤ))
  have hg : PosPoly g := alt_nonneg ((PosPoly.const 1).add PosPoly.var) _
  have low := transform_lower hp (n/p) g hg
  have hm := hg.diff.nonneg 0
  change 0 ≤ g 1 - g 0 at hm
  have h0 : 2 ≤ g 0 := by
    change 2 ≤ alt (n%p) _ 0
    convert alt_linear_min (n%p-2) using 2
    omega
  change 1 < transform p (n/p) g
  split at low <;> omega

theorem prime_base_one_iff_digits (p n : ℕ) (hp : p.Prime) :
    b p n = 1 ↔ ∀ i ∈ p.digits n, i = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,b,a,weight,digitProduct,hp.not_dvd_one]
    rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.forall_mem_cons]
    by_cases hd : n%p = 1
    · simpa [hd,b_digit_one hp n hd] using ih (n/p) (Nat.div_lt_self (by omega) hp.one_lt)
    · have hne : b p n ≠ 1 := by
        by_cases hh : n%p=0
        · exact (b_digit_zero hp n hn hh).ne'
        · exact (b_digit_large hp n (by omega)).ne'
      simp [hd,hne]

private theorem repunit_value (p r : ℕ) (hp : 1 < p) :
    Nat.ofDigits p (List.replicate r 1) = (p^r-1)/(p-1) := by
  have h (m : ℕ) : Nat.ofDigits p (List.replicate m 1) * (p-1) + 1 = p^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
      have hsub : p-1+1 = p := by omega
      ring_nf
      nlinarith
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem prime_base_one_iff (p n : ℕ) (hp : p.Prime) :
    b p n = 1 ↔ ∃ r : ℕ, n = (p^r-1)/(p-1) := by
  rw [prime_base_one_iff_digits p n hp]
  constructor
  · intro hd
    refine ⟨(p.digits n).length, ?_⟩
    rw [← repunit_value p _ hp.one_lt, ← List.eq_replicate_of_mem hd, Nat.ofDigits_digits]
  · rintro ⟨r,rfl⟩
    rw [← repunit_value p r hp.one_lt, Nat.digits_ofDigits p hp.one_lt]
    · simp
    · intro i hi
      have h := List.eq_of_mem_replicate hi
      simpa [h] using hp.one_lt
    · intro h
      simp

example : (List.range 10).map (b 2) = [1,1,3,1,7,3,7,1,15,7] := by decide

#print axioms prime_base_positive
#print axioms prime_base_one_iff
end PrimeDigitTransform
