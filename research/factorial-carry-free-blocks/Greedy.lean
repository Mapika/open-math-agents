import OMAStatements.Source

namespace Sigrist
open OMA.S_oeis_a279732

theorem prefix_bound (s m : ℕ) (h : NoCarry s m) (k : ℕ) :
    s % k.factorial + m % k.factorial < k.factorial := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hd : fdigit s k + fdigit m k ≤ k := by
      by_cases hk : k = 0
      · subst k
        simp [fdigit, Nat.mod_one]
      · exact h k (by omega)
    unfold fdigit at hd
    rw [Nat.factorial_succ, Nat.mul_comm (k+1), Nat.mod_mul, Nat.mod_mul]
    nlinarith [Nat.mul_le_mul_left k.factorial hd]

theorem digit_add (s m : ℕ) (h : NoCarry s m) (i : ℕ) :
    fdigit (s+m) i = fdigit s i + fdigit m i := by
  have p := prefix_bound s m h i
  have A := Nat.mod_add_div s i.factorial
  have B := Nat.mod_add_div m i.factorial
  have eqn : s + m = s % i.factorial + m % i.factorial +
      i.factorial*(s/i.factorial+m/i.factorial) := by linarith
  have hd : fdigit s i + fdigit m i < i+1 := by
    by_cases hi : i=0
    · subst i; simp [fdigit, Nat.mod_one]
    · have := h i (by omega); omega
  unfold fdigit at *
  rw [eqn, Nat.add_mul_div_left _ _ (Nat.factorial_pos i), Nat.div_eq_of_lt p,
    Nat.zero_add, Nat.add_mod, Nat.mod_eq_of_lt hd]

theorem fact_digit (k i : ℕ) (hk : 0 < k) :
    fdigit k.factorial i = if i=k then 1 else 0 := by
  rcases lt_trichotomy i k with h | h | h
  · rw [if_neg (by omega)]
    unfold fdigit
    apply Nat.mod_eq_zero_of_dvd
    rw [Nat.dvd_div_iff_mul_dvd (Nat.factorial_dvd_factorial (by omega)), Nat.mul_comm,
      ← Nat.factorial_succ]
    exact Nat.factorial_dvd_factorial h
  · subst i; simp [fdigit, Nat.factorial_pos, Nat.mod_eq_of_lt (show 1<k+1 by omega)]
  · rw [if_neg (by omega)]
    have lt : k.factorial < i.factorial := (Nat.factorial_lt hk).2 h
    simp [fdigit, Nat.div_eq_of_lt lt]

theorem fact_nc {s k : ℕ} (hk : 0<k) (hs : s<k.factorial) : NoCarry s k.factorial := by
  intro i hi
  rw [fact_digit _ _ hk]
  by_cases h : i=k
  · subst i; simp [fdigit, Nat.div_eq_of_lt hs, hi]
  · simp [h, fdigit, Nat.le_of_lt_succ (Nat.mod_lt (s/i.factorial) (Nat.succ_pos i))]

theorem succ_spec (n : ℕ) : a n < a (n+1) ∧ NoCarry (partialSum n) (a (n+1)) ∧
    ∀ m, a n < m → NoCarry (partialSum n) m → a (n+1) ≤ m := by
  let k := a n + partialSum n + 3
  have hk : 0<k := by dsimp[k]; omega
  have hs : partialSum n < k.factorial := by have := Nat.self_le_factorial k; dsimp[k] at *; omega
  have ha : a n < k.factorial := by have := Nat.self_le_factorial k; dsimp[k] at *; omega
  let T := {m : ℕ | a n < m ∧ NoCarry (partialSum n) m}
  have ne : T.Nonempty := ⟨_,ha,fact_nc hk hs⟩
  have hmem : sInf T ∈ T := Nat.sInf_mem ne
  exact ⟨hmem.1, hmem.2, fun m hm hc => Nat.sInf_le (show m∈T from ⟨hm,hc⟩)⟩

theorem partial_succ (n : ℕ) : partialSum (n+1) = partialSum n + a (n+1) := rfl

theorem partial_lt_of_term {n k : ℕ} (h : a n < k.factorial) : partialSum n < k.factorial := by
  induction n with
  | zero => exact Nat.factorial_pos _
  | succ n ih =>
    obtain ⟨ha,hc,_⟩ := succ_spec n
    have hi := ih (ha.trans h)
    have hp := prefix_bound _ _ hc k
    simpa [partial_succ, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt h] using hp

end Sigrist
namespace Sigrist
open OMA.S_oeis_a279732

theorem a_strict : StrictMono a := strictMono_nat_of_lt_succ (fun n => (succ_spec n).1)

theorem factorial_at (k : ℕ) (hk : 0<k) :
    ∃ n, a n < k.factorial ∧ a (n+1) = k.factorial := by
  classical
  have ex : ∃ n, k.factorial ≤ a n := ⟨_, a_strict.id_le k.factorial⟩
  have he := Nat.find_spec ex
  obtain ⟨n,hn⟩ : ∃ n, Nat.find ex = n+1 := by
    have h0 : Nat.find ex ≠ 0 := by
      intro hh
      rw [hh] at he
      exact Nat.not_le_of_lt (Nat.factorial_pos _) he
    exact ⟨Nat.find ex - 1,by omega⟩
  rw [hn] at he
  have hl : a n < k.factorial := by
    have hh := Nat.find_min ex (show n < Nat.find ex by omega)
    exact Nat.lt_of_not_ge hh
  exact ⟨n, hl, Nat.le_antisymm ((succ_spec n).2.2 _ hl
      (fact_nc hk (partial_lt_of_term hl))) he⟩

theorem residues_succ (k n : ℕ) :
    partialSum (n+1) % k.factorial = partialSum n % k.factorial + a (n+1) % k.factorial := by
  rw [partial_succ]
  exact Nat.add_mod_of_add_mod_lt (prefix_bound _ _ (succ_spec n).2.1 k)

theorem residue_stable (k : ℕ) :
    ∃ N, ∀ n, N ≤ n → partialSum n % k.factorial = partialSum N % k.factorial := by
  let f := fun n => partialSum n % k.factorial
  have hm : Monotone f := monotone_nat_of_le_succ fun n => by
    dsimp [f]; rw [residues_succ]; omega
  have hb : BddAbove (Set.range f) := ⟨k.factorial,by
    rintro _ ⟨n,rfl⟩
    exact Nat.le_of_lt (Nat.mod_lt _ (Nat.factorial_pos k))⟩
  obtain ⟨N,hN⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  exact ⟨N,fun n hn => le_antisymm (show f n ≤ f N by rw [hN]; exact le_csSup hb (Set.mem_range_self n)) (hm hn)⟩

theorem eventually_divides (k : ℕ) : ∃ N, ∀ n ≥ N, k.factorial ∣ a (n+1) := by
  obtain ⟨N,hN⟩ := residue_stable k
  refine ⟨N,fun n hn => Nat.dvd_of_mod_eq_zero ?_⟩
  have hr := residues_succ k n
  rw [hN _ (by omega), hN n hn] at hr
  omega

theorem eventually_digit (i : ℕ) (hi : 0 < i) : ∃ N, ∀ n ≥ N, fdigit (partialSum n) i = i := by
  obtain ⟨N,hN⟩ := eventually_divides (i+1)
  obtain ⟨M,hM⟩ := residue_stable (i+1)
  let j := a (max N M + 1) + i + 2
  have hj : i<j := by dsimp[j]; omega
  have hJ : a (max N M + 1) < j.factorial := by
    have := Nat.self_le_factorial j; dsimp[j] at *; omega
  obtain ⟨b,hb,hs⟩ := factorial_at j (by omega)
  have far : max N M + 1 < b+1 := a_strict.lt_iff_lt.mp (hs ▸ hJ)
  have st : ∀ n ≥ M, fdigit (partialSum n) i = fdigit (partialSum M) i := by
    intro n hn
    unfold fdigit
    rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_div_self (partialSum M),
      ← Nat.factorial_succ, hM _ hn]
  have hh : fdigit (partialSum (b+1)) j = 1 := by
    rw [partial_succ, digit_add _ _ (succ_spec b).2.1, hs, fact_digit _ _ (by omega), if_pos rfl]
    simp [fdigit, Nat.div_eq_of_lt (partial_lt_of_term hb)]
  have e : fdigit (partialSum (b+1)) i = i := by
    have lb := Nat.mod_lt (partialSum (b+1) / i.factorial) (Nat.succ_pos i)
    change fdigit (partialSum (b+1)) i < i+1 at lb
    by_contra hle
    have hc : NoCarry j.factorial i.factorial := by
      intro k hk
      rw [fact_digit _ _ (by omega), fact_digit _ _ hi]
      split_ifs <;> omega
    have nc : NoCarry (partialSum (b+1)) (j.factorial+i.factorial) := by
      intro k hk
      rw [digit_add _ _ hc, fact_digit _ _ (by omega), fact_digit _ _ hi]
      have hl := Nat.mod_lt (partialSum (b+1) / k.factorial) (Nat.succ_pos k)
      change fdigit (partialSum (b+1)) k < k+1 at hl
      split_ifs with h h h
      · omega
      · subst k; omega
      · subst k; omega
      · omega
    have ha := (succ_spec (b+1)).2.2 _ (show a (b+1) < j.factorial + i.factorial by rw [hs]; exact Nat.lt_add_of_pos_right (Nat.factorial_pos i)) nc
    have hl := (succ_spec (b+1)).1
    rw [hs] at hl
    have hd := Nat.dvd_sub (hN (b+1) (by omega)) (Nat.factorial_dvd_factorial (show i+1≤j by omega))
    have hu := Nat.le_of_dvd (show 0 < a (b+1+1) - j.factorial by omega) hd
    have hi' := (Nat.factorial_lt hi).2 (show i < i+1 by omega)
    omega
  exact ⟨M, fun n hn => (st _ hn).trans ((st (b+1) (by omega)).symm.trans e)⟩

theorem factorial_convergence (k : ℕ) : ∃ N, ∀ n ≥ N, partialSum n % k.factorial + 1 = k.factorial := by
  induction k with
  | zero => exact ⟨0,fun n _ => by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    have h : ∃ B, ∀ n ≥ B, fdigit (partialSum n) k = k := by
      by_cases hk : k = 0
      · subst k; exact ⟨0,fun n _ => by simp [fdigit, Nat.mod_one]⟩
      · exact eventually_digit k (by omega)
    obtain ⟨B,hB⟩ := h
    refine ⟨max A B, fun n hn => ?_⟩
    have ha := hA n (by omega)
    have hb := hB n (by omega)
    unfold fdigit at hb
    rw [Nat.factorial_succ, Nat.mul_comm (k+1), Nat.mod_mul, hb]
    nlinarith

theorem profinite_convergence (m : ℕ) (hm : 0 < m) : ∃ N, ∀ n ≥ N, m ∣ partialSum n + 1 := by
  obtain ⟨N,hN⟩ := factorial_convergence m
  refine ⟨N, fun n hn => dvd_trans (Nat.dvd_factorial hm le_rfl) ?_⟩
  have ha := hN n hn
  have hs := Nat.mod_add_div (partialSum n) m.factorial
  exact ⟨partialSum n / m.factorial + 1,by nlinarith⟩

end Sigrist
