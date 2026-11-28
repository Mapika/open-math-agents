import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1

/-! Fixed-prime carry certificates for a falling-factorial window. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3
open Finset

/-- Exactly which residue classes certify the prime inequality at every endpoint? -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ L t r : ℕ, r<p^t →
  ((∀ n : ℕ, L≤n → n ≡ r [MOD p^t] →
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p) ↔
    L≤r ∧ (r.descFactorial L).factorization p ≤ r.centralBinom.factorization p)

/-- Use every certified class at the small-prime precision; impose the remaining
prime tests on the full endpoint. -/
def H2 : Prop := ∀ k : ℕ, 17≤k →
  (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
  ∃ n : ℕ, k+2≤n ∧
    (∀ p : ℕ, p.Prime → p≤k+2 →
      let t := max (Nat.log p (k+2)+1) ((k+2).factorial.factorization p)
      let r := n % p^t
      k+2≤r ∧ (r.descFactorial (k+2)).factorization p ≤ r.centralBinom.factorization p) ∧
    ∀ p : ℕ, p.Prime → k+2<p →
      (n.descFactorial (k+2)).factorization p ≤ n.centralBinom.factorization p


lemma carry_lift {p n t r : ℕ} (hp : p.Prime) (hr : r < p^t)
    (he : n ≡ r [MOD p^t]) :
    r.centralBinom.factorization p ≤ n.centralBinom.factorization p := by
  let B := max (Nat.log p (n+n)) (Nat.log p (r+r)) + 1
  have hnB : Nat.log p (n+n) < B := by dsimp [B]; omega
  have hrB : Nat.log p (r+r) < B := by dsimp [B]; omega
  rw [Nat.centralBinom, Nat.centralBinom, two_mul, two_mul,
    Nat.factorization_choose' hp hrB, Nat.factorization_choose' hp hnB]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  have hit : i ≤ t := by
    by_contra! h
    have hlo := Nat.pow_le_pow_right hp.pos h
    have ha : p^(t+1) ≤ p^i := hlo
    have hb : 2*p^t ≤ p^(t+1) := by rw [pow_succ]; nlinarith [hp.two_le]
    have hmod := Nat.mod_le r (p^i)
    omega
  have hmod : n % p^i = r % p^i := he.of_dvd (pow_dvd_pow p hit)
  exact Finset.mem_filter.mpr ⟨hi, by rwa [hmod]⟩

lemma valuation_lift {p n t r : ℕ} (hp : p.Prime) (hr : r < p^t) (hr0 : 0<r)
    (hn0 : 0<n) (he : n ≡ r [MOD p^t]) :
    n.factorization p = r.factorization p := by
  have ne : ¬ p^t ∣ r := fun h => (not_le_of_gt hr) (Nat.le_of_dvd hr0 h)
  have ne' : ¬ p^t ∣ n := fun h => ne ((he.dvd_iff (dvd_refl _)).mp h)
  have bn : n.factorization p < t := by
    by_contra! h; exact ne' ((hp.pow_dvd_iff_le_factorization hn0.ne').mpr h)
  have br : r.factorization p < t := by
    by_contra! h; exact ne ((hp.pow_dvd_iff_le_factorization hr0.ne').mpr h)
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hr0.ne').mp
    exact (he.dvd_iff (pow_dvd_pow p bn.le)).mp (Nat.ordProj_dvd n p)
  · apply (hp.pow_dvd_iff_le_factorization hn0.ne').mp
    exact (he.dvd_iff (pow_dvd_pow p br.le)).mpr (Nat.ordProj_dvd r p)

lemma window_lift {p n t r L : ℕ} (hp : p.Prime) (hr : r < p^t)
    (hn : L ≤ n) (hl : L ≤ r) (he : n ≡ r [MOD p^t]) :
    (n.descFactorial L).factorization p = (r.descFactorial L).factorization p := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hmod : (n-L) ≡ (r-L) [MOD p^t] := by
      have hh : n-L+L ≡ r-L+L [MOD p^t] := by simpa [Nat.sub_add_cancel (by omega : L≤n), Nat.sub_add_cancel (by omega : L≤r)] using he
      exact Nat.ModEq.add_right_cancel' L hh
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (by omega)).ne', Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (by omega)).ne', Finsupp.add_apply,Finsupp.add_apply,
      ih (by omega) (by omega), valuation_lift hp (by omega) (by omega) (by omega) hmod]

lemma spike_upper {p r K : ℕ} (hp : p.Prime) (hr : r < p^K) :
    (p^K+r).centralBinom.factorization p ≤ r.centralBinom.factorization p+1 := by
  let n := p^K+r
  have pp := Nat.pow_pos hp.pos (n:=K)
  have hn : n+n < p^(K+2) := by
    dsimp [n]; rw [pow_add]; nlinarith [Nat.mul_le_mul_left (p^K) (show 4≤p^2 by nlinarith [hp.two_le])]
  have hr' : Nat.log p (r+r) < K+2 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr (by dsimp [n] at hn; omega)
  have hn' := (Nat.log_lt_iff_lt_pow hp.one_lt (by dsimp [n]; omega : n+n ≠ 0)).mpr hn
  change n.centralBinom.factorization p ≤ _
  rw [Nat.centralBinom, Nat.centralBinom, two_mul, two_mul, Nat.factorization_choose' hp hn',
    Nat.factorization_choose' hp hr']
  let C := (Ico 1 (K+2)).filter (fun i => p^i ≤ r%p^i+r%p^i)
  have sub : ((Ico 1 (K+2)).filter (fun i => p^i ≤ n%p^i+n%p^i)) ⊆ insert (K+1) C := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    by_cases hh : i=K+1
    · exact mem_insert.mpr (Or.inl hh)
    · have hiK : i≤K := by have := mem_Ico.mp hi; omega
      have he : n ≡ r [MOD p^i] := by
        dsimp [n, Nat.ModEq]
        simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p hiK) : p^i ∣ p^K)]
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hi, by rwa [←show n%p^i = r%p^i from he]⟩))
  exact (card_le_card sub).trans (Finset.card_insert_le ..)

lemma term_dvd {n i L : ℕ} (hi : i<L) : n-i ∣ n.descFactorial L := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [Nat.descFactorial_succ]
    by_cases he : i=L
    · subst i; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _


/-- A residue with one window offset zero modulo the full modulus has arbitrarily
late counterexamples. A single remote digit raises the denominator valuation
without generating intervening carries in the numerator. -/
theorem low_residue_failure {p t r L : ℕ} (hp : p.Prime) (hr : r<p^t) (hl : r<L)
    (N : ℕ) : ∃ n : ℕ, N≤n ∧ L≤n ∧ n ≡ r [MOD p^t] ∧
      n.centralBinom.factorization p < (n.descFactorial L).factorization p := by
  let K := max (N+L+t) (r.centralBinom.factorization p+2)
  have hKN : N+L+t ≤ K := le_max_left .. 
  have hKC : r.centralBinom.factorization p+2 ≤ K := le_max_right ..
  have hpK : K < p^K := Nat.lt_pow_self hp.one_lt
  have htr : p^t ≤ p^K := Nat.pow_le_pow_right hp.pos (by omega)
  let n := p^K+r
  have hnL : L≤n := by dsimp [n]; omega
  have he : n ≡ r [MOD p^t] := by
    dsimp [n,Nat.ModEq]
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (by omega : t≤K)) : p^t ∣ p^K)]
  have hdiv : p^K ∣ n.descFactorial L := by
    apply dvd_trans _ (term_dvd (n:=n) hl)
    simp [n]
  have hlo := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hnL).ne').mp hdiv
  have hhi := spike_upper hp (hr.trans_le htr)
  refine ⟨n,by dsimp [n]; omega,hnL,he,?_⟩
  dsimp [n] at *
  omega

theorem cylinder_iff : H1 := by
  intro p hp L t r hr
  constructor
  · intro all
    have hL : L ≤ r := by
      by_contra! h
      obtain ⟨n,_,hn,he,hbad⟩ := low_residue_failure hp hr h 0
      exact (not_lt_of_ge (all n hn he)) hbad
    exact ⟨hL,all r hL (Nat.ModEq.refl _)⟩
  · rintro ⟨hL,good⟩ n hn he
    rw [window_lift hp hr hn hL he]
    exact good.trans (carry_lift hp hr he)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1.H3 := by
  intro localTest bulk k hk witness
  obtain ⟨n,hL,small,large⟩ := bulk k hk witness
  refine ⟨n,(Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr hL).ne'
    (Nat.centralBinom_ne_zero _)).mp ?_⟩
  intro p hp
  by_cases hsmall : p≤k+2
  · let t := max (Nat.log p (k+2)+1) ((k+2).factorial.factorization p)
    have hpp := Nat.pow_pos hp.pos (n:=t)
    have cert := small p hp hsmall
    apply (localTest p hp (k+2) t (n%p^t) (Nat.mod_lt _ hpp)).mpr cert n hL
    exact (Nat.mod_modEq ..).symm
  · exact large p hp (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3
