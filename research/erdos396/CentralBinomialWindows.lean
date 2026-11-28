import Mathlib

/-!
STATUS: PARTIAL. Compare Erdős problems 396 and 727 for a fixed window length.
The shifted central-binomial identity and agreement at primes above twice the
window length occur in the Plasma AI central-binomial product-window note L23.
The gcd below gives an exact pointwise test. Its maximal value is computed
from a finite lcm and is attained on an entire arithmetic progression.
See Frenkel and Pelikán, Proposition 2, for general resultant-period bounds.
Source questions: https://www.erdosproblems.com/396 and https://www.erdosproblems.com/727.
-/

namespace CentralBinomialWindows
open Finset

def window (n k : ℕ) : ℕ := ∏ i ∈ range k, (n+1+i)

def multiplier (n k : ℕ) : ℕ := ∏ j ∈ range k, (2 * (2*(n+j)+1))

def correction (n k : ℕ) : ℕ := Nat.gcd (window n k ^ 2) (multiplier n k)

theorem window_pos (n k : ℕ) : 0 < window n k := prod_pos fun _ _ => by omega

theorem window_eq_desc (n k : ℕ) : window n k = (n+k).descFactorial k := by
  rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range, window]

theorem shift_identity (n k : ℕ) :
    window n k * (n+k).centralBinom = multiplier n k * n.centralBinom := by
  induction k with
  | zero => simp [window, multiplier]
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ (n+k)
    rw [window, prod_range_succ, ← window, multiplier, prod_range_succ, ← multiplier]
    rw [show n+1+k=n+k+1 by omega, show n+(k+1)=n+k+1 by omega, mul_assoc, h]
    calc
      _ = (2*(2*(n+k)+1)) * (window n k * (n+k).centralBinom) := by ring
      _ = _ := by rw [ih]; ring

theorem witness_iff (n k : ℕ) :
    window n k ∣ (n+k).centralBinom ↔ window n k ^ 2 / correction n k ∣ n.centralBinom := by
  have hw := window_pos n k
  have hg : 0 < correction n k := Nat.gcd_pos_of_pos_left _ (by positivity)
  rw [correction, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg,
    Nat.dvd_gcd_mul_iff_dvd_mul, ← shift_identity, pow_two, Nat.mul_dvd_mul_iff_left hw]

theorem forward (n k : ℕ) (h : (n+k).factorial^2 ∣ (2*n).factorial) :
    (n+k).descFactorial k ∣ (n+k).centralBinom := by
  have hf : n.factorial * window n k = (n+k).factorial := by
    rw [window_eq_desc, Nat.add_descFactorial_eq_ascFactorial, Nat.factorial_mul_ascFactorial]
  have hb : (2*n).factorial = n.factorial^2 * n.centralBinom := by
    have h' := Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega)
    rw [show 2*n-n=n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h'
    rw [← h']; ring
  rw [← hf, mul_pow, hb, Nat.mul_dvd_mul_iff_left (by positivity : 0 < n.factorial ^ 2)] at h
  rw [← window_eq_desc, witness_iff]
  exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans h

def columnWeight (j k : ℕ) : ℕ := ∏ i ∈ range k, Nat.dist (2*(i+1)) (2*j+1)

def columnLCM (k : ℕ) : ℕ := (range k).lcm fun j => columnWeight j k

def sharpBound (k : ℕ) : ℕ := 2^k * columnLCM k ^ 2

private theorem dist_ne (i j : ℕ) : Nat.dist (2*(i+1)) (2*j+1) ≠ 0 := by
  unfold Nat.dist
  omega

theorem columnWeight_pos (j k : ℕ) : 0 < columnWeight j k :=
  prod_pos fun i _ => Nat.pos_of_ne_zero (dist_ne i j)

theorem columnLCM_pos (k : ℕ) : 0 < columnLCM k :=
  Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun j _ => (columnWeight_pos j k).ne'

theorem columnWeight_dvd_columnLCM {j k : ℕ} (hj : j < k) : columnWeight j k ∣ columnLCM k :=
  Finset.dvd_lcm (mem_range.mpr hj)

private theorem row_eq_column {i k : ℕ} (hi : i < k) :
    (∏ j ∈ range k, Nat.dist (2*(i+1)) (2*j+1)) = columnWeight (k-1-i) k := by
  unfold columnWeight
  rw [← prod_range_reflect (fun j => Nat.dist (2*(j+1)) (2*(k-1-i)+1)) k]
  apply prod_congr rfl
  intro j hj
  have := mem_range.mp hj
  unfold Nat.dist
  omega

private theorem dvd_difference {d n i j : ℕ} (ha : d ∣ n+1+i) (hb : d ∣ 2*(n+j)+1) :
    d ∣ Nat.dist (2*(i+1)) (2*j+1) := by
  have ha' : d ∣ 2*n+2*(i+1) := by
    rw [show 2*n+2*(i+1) = 2*(n+1+i) by ring]
    exact ha.trans (dvd_mul_left ..)
  have hb' : d ∣ 2*n+(2*j+1) := by
    convert hb using 1
    ring
  rw [← Nat.dist_add_add_left (2*n), Nat.dist]
  exact dvd_add (Nat.dvd_sub ha' hb') (Nat.dvd_sub hb' ha')

private def oddPart (n k : ℕ) : ℕ := ∏ j ∈ range k, (2*(n+j)+1)

private theorem val_dvd {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ∣ y) (p : ℕ) :
    x.factorization p ≤ y.factorization p :=
  (Nat.factorization_le_iff_dvd hx hy).mpr h p

private theorem val_pow2 (x p : ℕ) : (x^2).factorization p = 2 * x.factorization p := by
  simp [Nat.factorization_pow, Finsupp.smul_apply]

private theorem odd_gcd_dvd (n k : ℕ) :
    (window n k ^ 2).gcd (oddPart n k) ∣ columnLCM k ^ 2 := by
  by_cases hk : k = 0
  · simp [hk, window, oddPart, columnLCM]
  have hnon : (range k).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hw := window_pos n k
  have ho : 0 < oddPart n k := prod_pos fun _ _ => by omega
  have hL := columnLCM_pos k
  have hg := Nat.gcd_pos_of_pos_left (oddPart n k) (pow_pos hw 2)
  apply (Nat.factorization_le_iff_dvd hg.ne' (pow_pos hL 2).ne').mp
  intro p
  by_cases hp : p.Prime
  · obtain ⟨i,hi,hI⟩ := exists_max_image (range k) (fun i => (n+1+i).factorization p) hnon
    obtain ⟨j,hj,hJ⟩ := exists_max_image (range k) (fun j => (2*(n+j)+1).factorization p) hnon
    rw [val_pow2]
    by_cases hij : (n+1+i).factorization p ≤ (2*(n+j)+1).factorization p
    · have hcol : (window n k).factorization p ≤ (columnWeight j k).factorization p := by
        unfold window columnWeight
        rw [Nat.factorization_prod_apply (fun _ _ => by omega),
          Nat.factorization_prod_apply (fun t _ => dist_ne t j)]
        apply sum_le_sum
        intro t ht
        apply (hp.pow_dvd_iff_le_factorization (dist_ne t j)).mp
        exact dvd_difference (Nat.ordProj_dvd _ _)
          ((hp.pow_dvd_iff_le_factorization (by omega)).mpr ((hI t ht).trans hij))
      have hto := val_dvd hg.ne' (pow_pos hw 2).ne' (Nat.gcd_dvd_left ..) p
      rw [val_pow2] at hto
      exact hto.trans (Nat.mul_le_mul_left 2 (hcol.trans (val_dvd (columnWeight_pos j k).ne'
        hL.ne' (columnWeight_dvd_columnLCM (mem_range.mp hj)) p)))
    · have hrow : (oddPart n k).factorization p ≤ (columnWeight (k-1-i) k).factorization p := by
        unfold oddPart
        rw [← row_eq_column (mem_range.mp hi), Nat.factorization_prod_apply (fun _ _ => by omega),
          Nat.factorization_prod_apply (fun t _ => dist_ne i t)]
        apply sum_le_sum
        intro t ht
        apply (hp.pow_dvd_iff_le_factorization (dist_ne i t)).mp
        exact dvd_difference ((hp.pow_dvd_iff_le_factorization (by omega)).mpr
          ((hJ t ht).trans (by omega))) (Nat.ordProj_dvd _ _)
      have hto := val_dvd hg.ne' ho.ne' (Nat.gcd_dvd_right ..) p
      have hi' := mem_range.mp hi
      have hmid := hrow.trans (val_dvd (columnWeight_pos (k-1-i) k).ne' hL.ne'
        (columnWeight_dvd_columnLCM (by omega)) p)
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem correction_dvd_sharpBound (n k : ℕ) : correction n k ∣ sharpBound k := by
  have hmul : multiplier n k = 2^k * oddPart n k := by simp [multiplier, oddPart, prod_mul_distrib]
  unfold correction sharpBound
  rw [hmul]
  exact (Nat.gcd_mul_right_dvd_mul_gcd ..).trans
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (odd_gcd_dvd n k))

private theorem lower_odd_dist (i j : ℕ) : Odd (Nat.dist (2*(i+1)) (2*j+1)) := by
  rw [Nat.odd_iff]
  unfold Nat.dist
  omega

private theorem lower_odd_product {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ i ∈ s, Odd (f i)) :
    Odd (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem lower_odd_weight (j k : ℕ) : Odd (columnWeight j k) :=
  lower_odd_product fun i _ => lower_odd_dist i j

/-- Each individual absolute difference divides the matched window factor.
The sign of the difference may depend on the row. -/
private theorem lower_dist_dvd {n i j : ℕ}
    (hd : Nat.dist (2*(i+1)) (2*j+1) ∣ 2*(n+j)+1) :
    Nat.dist (2*(i+1)) (2*j+1) ∣ n+1+i := by
  apply (lower_odd_dist i j).coprime_two_right.dvd_of_dvd_mul_left
  by_cases h : 2*(i+1) ≤ 2*j+1
  · have he : 2*(n+j)+1 = 2*(n+1+i) + Nat.dist (2*(i+1)) (2*j+1) := by
      unfold Nat.dist
      omega
    rw [he] at hd
    exact (Nat.dvd_add_left dvd_rfl).mp hd
  · have he : 2*(n+1+i) = (2*(n+j)+1) + Nat.dist (2*(i+1)) (2*j+1) := by
      unfold Nat.dist
      omega
    rw [he]
    exact dvd_add hd dvd_rfl

/-- At a suitable index the correction is divisible by the square of any one column. -/
theorem column_square_attained {j k : ℕ} (hj : j < k) :
    ∃ n, columnWeight j k ^ 2 ∣ correction n k := by
  obtain ⟨t,ht⟩ := (lower_odd_weight j k).pow (n := 2)
  let n := t*(2*j+1)
  have hb : columnWeight j k ^ 2 ∣ 2*(n+j)+1 := by
    refine ⟨2*j+1, ?_⟩
    rw [ht]
    dsimp [n]
    ring
  have hw : columnWeight j k ∣ window n k := by
    apply prod_dvd_prod_of_dvd
    intro i hi
    apply lower_dist_dvd
    exact (dvd_prod_of_mem (fun m => Nat.dist (2*(m+1)) (2*j+1)) hi).trans
      ((dvd_pow_self (columnWeight j k) (by decide : 2 ≠ 0)).trans hb)
  refine ⟨n,Nat.dvd_gcd (pow_dvd_pow_of_dvd hw 2) ?_⟩
  exact (dvd_mul_of_dvd_right hb 2).trans
    (dvd_prod_of_mem (fun q => 2*(2*(n+q)+1)) (mem_range.mpr hj))

theorem correction_two_part_attained (k : ℕ) : ∃ n, 2^k ∣ correction n k := by
  cases k with
  | zero => exact ⟨0,by simp⟩
  | succ k =>
    let m := 2^(k+1)
    have hm : 0 < m := by dsimp [m]; positivity
    have he : m-1+1 = m := by omega
    have hw : m ∣ window (m-1) (k+1) := by
      have h := dvd_prod_of_mem (fun i => m-1+1+i) (mem_range.mpr (Nat.zero_lt_succ k))
      simpa only [he, Nat.add_zero, window] using h
    have hq : 2^(k+1) ∣ multiplier (m-1) (k+1) := by
      simpa [multiplier] using prod_dvd_prod_of_dvd (s := range (k+1)) (fun _ => 2)
        (fun j => 2*(2*(m-1+j)+1)) (fun _ _ => dvd_mul_right ..)
    exact ⟨m-1, Nat.dvd_gcd (hw.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) hq⟩

theorem sharpBound_dvd_of_universal {k U : ℕ} (hU : ∀ n, correction n k ∣ U) :
    sharpBound k ∣ U := by
  by_cases hzero : U = 0
  · simp [hzero]
  have hodd : Odd (columnLCM k) := Odd.of_dvd_nat (lower_odd_product
    (s := range k) (fun j _ => lower_odd_weight j k)) ((range k).lcm_dvd_prod _)
  obtain ⟨n,hn⟩ := correction_two_part_attained k
  apply (hodd.coprime_two_left.pow k 2).mul_dvd_of_dvd_of_dvd (hn.trans (hU n))
  by_cases hek : k = 0
  · simp [hek,columnLCM]
  have hl : columnLCM k ≠ 0 := by obtain ⟨w,hw⟩ := hodd; omega
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hl) hzero).mp
  intro p
  obtain ⟨j,hj,hsup⟩ := exists_mem_eq_sup (s := range k) (nonempty_range_iff.mpr hek)
    (fun a => (columnWeight a k).factorization p)
  have he : (columnLCM k).factorization p = (columnWeight j k).factorization p := by
    rw [columnLCM, Finset.factorization_lcm (fun a _ => by obtain ⟨w,hw⟩ := lower_odd_weight a k; omega)]
    exact hsup
  obtain ⟨x,hx⟩ := column_square_attained (mem_range.mp hj)
  have hfac := (Nat.factorization_le_iff_dvd
    (pow_ne_zero 2 (by obtain ⟨w,hw⟩ := lower_odd_weight j k; omega)) hzero).mpr (hx.trans (hU x)) p
  simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, he] using hfac

theorem correction_congr {n m k : ℕ} (h : n ≡ m [MOD sharpBound k]) :
    correction n k = correction m k := by
  have hw : window n k ≡ window m k [MOD sharpBound k] :=
    Nat.ModEq.prod fun i _ => (h.add_right 1).add_right i
  have hq : multiplier n k ≡ multiplier m k [MOD sharpBound k] :=
    Nat.ModEq.prod fun j _ => (((h.add_right j).mul_left 2).add_right 1).mul_left 2
  have step {x y : ℕ} (hx : window x k ≡ window y k [MOD sharpBound k])
      (hy : multiplier x k ≡ multiplier y k [MOD sharpBound k]) :
      correction x k ∣ correction y k := by
    have hd := correction_dvd_sharpBound x k
    exact Nat.dvd_gcd (((hx.pow 2).dvd_iff hd).mp (Nat.gcd_dvd_left ..))
      ((hy.dvd_iff hd).mp (Nat.gcd_dvd_right ..))
  exact Nat.dvd_antisymm (step hw hq) (step hw.symm hq.symm)


/-- Congruent inputs preserve divisibility of both window polynomials by the modulus. -/
private theorem correction_dvd_congr {x y k m : ℕ} (h : x ≡ y [MOD m]) :
    m ∣ correction x k ↔ m ∣ correction y k := by
  have hw : window x k ≡ window y k [MOD m] :=
    Nat.ModEq.prod fun i _ => (h.add_right 1).add_right i
  have hq : multiplier x k ≡ multiplier y k [MOD m] :=
    Nat.ModEq.prod fun j _ => (((h.add_right j).mul_left 2).add_right 1).mul_left 2
  simp only [correction, Nat.dvd_gcd_iff, (hw.pow 2).dvd_iff dvd_rfl, hq.dvd_iff dvd_rfl]

private theorem correction_positive (n k : ℕ) : 0 < correction n k :=
  Nat.gcd_pos_of_pos_left _ (pow_pos (window_pos ..) _)

/-- A single index realizes the lcm of all corrections on any finite nonempty set. -/
theorem lcm_attained_on (k : ℕ) (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ n, s.lcm (fun r => correction r k) ∣ correction n k := by
  classical
  let C := s.lcm (fun r => correction r k)
  have hc : C ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun r _ => (correction_positive r k).ne'
  have localMax (p : ℕ) : ∃ r, p ^ C.factorization p ∣ correction r k := by
    obtain ⟨r, hr, he⟩ := s.exists_mem_eq_sup hs (fun r => (correction r k).factorization p)
    have heq : C.factorization p = (correction r k).factorization p :=
      (Finset.factorization_lcm (fun t _ => (correction_positive t k).ne') p).trans he
    exact ⟨r, heq ▸ Nat.ordProj_dvd _ _⟩
  choose a ha using localMax
  let q (p : ℕ) := p ^ C.factorization p
  have hnz : ∀ p ∈ C.primeFactors, q p ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hco : (C.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime q) :=
    fun p hp r hr hpr => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr) hpr
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset a q C.primeFactors hnz hco
  refine ⟨n, ?_⟩
  change C ∣ correction n k
  calc
    C = ∏ p ∈ C.primeFactors, q p := Nat.prod_primeFactors_pow_factorization hc
    _ = C.primeFactors.lcm q := (Finset.lcm_eq_prod hco).symm
    _ ∣ correction n k := Finset.lcm_dvd fun p hp => (correction_dvd_congr (hn p hp)).mpr (ha p)

/-- The largest correction is attained already in one period, and on a full
arithmetic progression thereafter. -/
theorem maximum_progression (k : ℕ) :
    ∃ r < sharpBound k, ∀ t : ℕ, correction (r + t * sharpBound k) k = sharpBound k := by
  let D := sharpBound k
  have hD : 0 < D := Nat.mul_pos (by positivity) (pow_pos (columnLCM_pos k) _)
  have hs : (range D).Nonempty := ⟨0, mem_range.mpr hD⟩
  obtain ⟨n, hn⟩ := lcm_attained_on k (range D) hs
  have hmax : D ∣ (range D).lcm (fun r => correction r k) := by
    apply sharpBound_dvd_of_universal
    intro x
    rw [← correction_congr (Nat.mod_modEq x D)]
    exact Finset.dvd_lcm (mem_range.mpr (Nat.mod_lt x hD))
  have he := Nat.dvd_antisymm (correction_dvd_sharpBound n k) (hmax.trans hn)
  refine ⟨n % D, Nat.mod_lt n hD, fun t => ?_⟩
  have hmod : (n % D + t * D) ≡ n [MOD D] := by
    simp [Nat.ModEq, Nat.add_mod]
  exact (correction_congr hmod).trans he

/-- Single 727 witnesses at unbounded lengths give
unboundedly many 396 witnesses for each fixed length. -/
theorem unbounded_transfer (H : ∀ bound : ℕ, ∃ K ≥ bound, ∃ n : ℕ,
    (n+K).factorial^2 ∣ (2*n).factorial)
    (k T : ℕ) : ∃ m : ℕ, T < m ∧ m.descFactorial (k+1) ∣ m.centralBinom := by
  obtain ⟨K, hK, n, hn⟩ := H (k + T + 2)
  refine ⟨n+K, by omega, ?_⟩
  have mono (m a b : ℕ) (hab : a ≤ b) : m.descFactorial a ∣ m.descFactorial b := by
    induction b, hab using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => exact ih.trans (by rw [Nat.descFactorial_succ]; exact dvd_mul_left ..)
  exact (mono _ _ _ (by omega : k+1 ≤ K)).trans (forward n K hn)

#print axioms witness_iff
#print axioms unbounded_transfer
#print axioms correction_dvd_sharpBound
#print axioms maximum_progression
end CentralBinomialWindows
