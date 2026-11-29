import OMAStatements.S_oeis_a354803
/-!
# Products and prime powers in Shannon’s coprime walk
STATUS: PARTIAL. We prove that the consecutive products A354804 form a permutation,
and every prime power occurs in the original A354803 walk. The mixed-factor case
of term coverage remains open. Thomas Ordowski and N. J. A. Sloane discussed the
earlier fresh-prime and return-to-one argument for A088177 and A088178, whose
selection rule omits the coprimality condition. Here coprimality also forces a
prime-power product to have 1 as an endpoint.
Sources: https://oeis.org/A354803, https://oeis.org/A354804, https://oeis.org/A088178
-/

namespace CoprimeWalk
open OMA.S_oeis_a354803 Filter
noncomputable section

def v (n : ℕ) := (terms n).headD 0
def edge (n : ℕ) := v (n+1) * v n

theorem v_zero : v 0 = 1 := rfl
theorem v_next (n : ℕ) : v (n+1) = next (terms n) := rfl
theorem v_eq_a (n : ℕ) : v n = a (n+1) := by simp [v,a]
theorem prods_zero : prods (terms 0) = [] := rfl
theorem prods_step (n : ℕ) : prods (terms (n+1)) = edge n :: prods (terms n) := by
  cases n <;> rfl

theorem mem_prods {t n : ℕ} : t ∈ prods (terms n) ↔ ∃ j < n, edge j = t := by
  induction n with
  | zero => simp [prods_zero]
  | succ n ih =>
    rw [prods_step,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨j,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact Or.inr ⟨j,h,rfl⟩
      · exact Or.inl rfl

def allowed (n m : ℕ) := 0 < m ∧ Nat.Coprime m (v n) ∧ m*v n ∉ prods (terms n)
theorem next_le {n m : ℕ} (h : allowed n m) : v (n+1) ≤ m :=
  Nat.sInf_le (s := {x | allowed n x}) h

theorem spec_of_pos (n : ℕ) (h : 0 < v n) : allowed n (v (n+1)) := by
  change sInf {m | allowed n m} ∈ {m | allowed n m}
  apply Nat.sInf_mem
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (v n + (prods (terms n)).sum + 1)
  refine ⟨p,hprime.pos,hprime.coprime_iff_not_dvd.mpr (fun hd => ?_),?_⟩
  · have := Nat.le_of_dvd h hd
    omega
  · intro hm
    have := List.le_sum_of_mem hm
    have := Nat.le_mul_of_pos_right p h
    omega

theorem vpos (n : ℕ) : 0 < v n := by
  induction n with
  | zero => decide
  | succ n ih => exact (spec_of_pos n ih).1

theorem spec (n : ℕ) : allowed n (v (n+1)) := spec_of_pos n (vpos n)

theorem edge_injective : Function.Injective edge := by
  have sep {i j : ℕ} (h : i < j) : edge i ≠ edge j := by
    intro he
    exact (spec j).2.2 (mem_prods.mpr ⟨i,h,he⟩)
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (sep h he).elim
  · exact h
  · exact (sep h he.symm).elim

theorem edge_escape (m : ℕ) : ∃ N, ∀ n ≥ N, m < edge n := by
  have h : Tendsto edge atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using edge_injective.tendsto_cofinite
  exact tendsto_atTop_atTop.mp h (m+1)

theorem prime_allowed {p n : ℕ} (hp : p.Prime) (h : ∀ i ≤ n, ¬p ∣ v i) : allowed n p := by
  refine ⟨hp.pos,hp.coprime_iff_not_dvd.mpr (h n le_rfl),?_⟩
  intro hm
  obtain ⟨j,hj,he⟩ := mem_prods.mp hm
  have hd : p ∣ edge j := he.symm ▸ dvd_mul_right p (v n)
  rcases hp.dvd_mul.mp hd with a|b
  · exact h _ (by omega) a
  · exact h _ (by omega) b

theorem prime_hits (p : ℕ) (hp : p.Prime) : ∃ n, p ∣ v n := by
  by_contra! h
  have bound (n : ℕ) : v n ≤ p := by
    cases n with
    | zero => rw [v_zero]; exact hp.one_lt.le
    | succ n => exact next_le (prime_allowed hp (fun i _ => h i))
  obtain ⟨N,hN⟩ := edge_escape (p*p)
  have := hN N le_rfl
  exact (not_lt_of_ge (Nat.mul_le_mul (bound (N+1)) (bound N))) this

theorem ones (b : ℕ) : ∃ n ≥ b, v n = 1 := by
  let M := ∑ i ∈ Finset.range (b+2), v i
  obtain ⟨p,hM,hp⟩ := Nat.exists_infinite_primes (M+2)
  have hit := prime_hits p hp
  let k := Nat.find hit
  have hk : p ∣ v k := Nat.find_spec hit
  have before (i) (hi : i < k) : ¬p ∣ v i := Nat.find_min hit hi
  have late : b+2 ≤ k := by
    by_contra! hh
    have hle : v k ≤ M := Finset.single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hh)
    have := Nat.le_of_dvd (vpos _) hk
    omega
  obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have hjp : v (j+1) = p := by
    apply Nat.le_antisymm (next_le (prime_allowed hp (fun i hi => before i (by omega))))
    rw [←hj]; exact Nat.le_of_dvd (vpos _) hk
  by_cases hone : v j = 1
  · exact ⟨j,by omega,hone⟩
  refine ⟨j+2,by omega, Nat.le_antisymm (next_le (n:=j+1) ?_) (vpos _)⟩
  refine ⟨by decide,Nat.coprime_one_left _,?_⟩
  rw [one_mul,hjp,prods_step,List.mem_cons]
  rintro (he|hm)
  · have eq : p * 1 = p * v j := by simpa [edge,hjp] using he
    exact hone (Nat.eq_of_mul_eq_mul_left hp.pos eq).symm
  · obtain ⟨i,hi,he⟩ := mem_prods.mp hm
    have hd : p ∣ edge i := he.symm ▸ dvd_refl p
    rcases hp.dvd_mul.mp hd with h|h
    · exact before (i+1) (by omega) h
    · exact before i (by omega) h

theorem every_product (m : ℕ) (hm : 0 < m) : ∃ n, edge n = m := by
  by_contra! h
  obtain ⟨N,hN⟩ := edge_escape m
  obtain ⟨n,hn,he⟩ := ones N
  have ha : allowed n m := by
    refine ⟨hm,he ▸ Nat.coprime_one_right _,?_⟩
    rw [he,mul_one]
    exact fun hz => (mem_prods.mp hz).elim (fun j hh => h j hh.2)
  have hl := next_le ha
  have hh := hN n hn
  exact (not_lt_of_ge hl) (by simpa [edge,he] using hh)

end
end CoprimeWalk

namespace ShannonProducts

theorem coprime_prime_power_ends {p a b k : ℕ} (hp : Nat.Prime p)
    (hab : Nat.Coprime a b) (h : a*b=p^k) :
    (a=1 ∧ b=p^k) ∨ (a=p^k ∧ b=1) := by
  have ha : a ∣ p^k := h ▸ dvd_mul_right a b
  have hb : b ∣ p^k := h ▸ dvd_mul_left b a
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp hb
  cases i with
  | zero => simp only [pow_zero] at hi; exact Or.inl ⟨hi,by simpa [hi] using h⟩
  | succ i =>
    cases j with
    | zero => simp only [pow_zero] at hj; exact Or.inr ⟨by simpa [hj] using h,hj⟩
    | succ j =>
      have hpa : p ∣ a := by rw [hi,pow_succ]; exact dvd_mul_left .. 
      have hpb : p ∣ b := by rw [hj,pow_succ]; exact dvd_mul_left .. 
      exact False.elim <| hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

end ShannonProducts

namespace CoprimeWalk
open OMA.S_oeis_a354803

/-- Positive-index form of the companion sequence's whole permutation claim. -/
theorem products_permute : Set.BijOn (fun n : ℕ => a n * a (n+1)) {n | 1 ≤ n} {m | 1 ≤ m} := by
  have shift (j : ℕ) : a (j+1) * a (j+1+1) = edge j := by
    rw [← v_eq_a, ← v_eq_a, mul_comm]; rfl
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by change 1≤n at hn; omega⟩
    change 1 ≤ a (j+1) * a (j+1+1)
    rw [shift]
    exact Nat.mul_pos (vpos _) (vpos _)
  · intro n hn k hk h
    obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by change 1≤n at hn; omega⟩
    obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by change 1≤k at hk; omega⟩
    exact congrArg (·+1) (edge_injective ((shift j).symm.trans (h.trans (shift i))))
  · intro m hm
    obtain ⟨n,hn⟩ := every_product m hm
    exact ⟨n+1,by simp,(shift n).trans hn⟩

theorem prime_power_terms (p k : ℕ) (hp : p.Prime) : ∃ n : ℕ, 1≤n ∧ a n = p^k := by
  obtain ⟨j,he⟩ := every_product (p^k) (pow_pos hp.pos k)
  rcases ShannonProducts.coprime_prime_power_ends hp (spec j).2.1 he with h | h
  · exact ⟨j+1,by omega,(v_eq_a j).symm.trans h.2⟩
  · exact ⟨j+2,by omega,(v_eq_a (j+1)).symm.trans h.1⟩

end CoprimeWalk
#print axioms CoprimeWalk.products_permute
#print axioms CoprimeWalk.prime_power_terms
