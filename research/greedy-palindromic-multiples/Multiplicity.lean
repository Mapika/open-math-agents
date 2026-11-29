import OMAStatements.S_oeis_a342347

/-!
# A multiplicity-preserving improvement at every width from 28 onward

For Wu's A342347 and Alekseyev's repunit prediction. The separate registered
digit-set disproof by weizj99 in open-math-agents #89487 uses a different
candidate. Here the competitor retains exactly the previous counts of every
nonzero digit, and has twenty additional zeros.
-/

namespace PalMultiplicity

def P (k : ℕ) := 21881188 * (10^k - 1)
def Q (k : ℕ) := 402217744804345175824 * P k

private def block (s : List ℕ) (t : ℕ) :=
  s ++ (List.replicate t 9 ++ s.reverse)

private theorem nines (t : ℕ) : Nat.ofDigits 10 (List.replicate t 9) + 1 = 10^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ←ih]
    ring

private theorem block_digits (a : ℕ) (u : List ℕ) (X t : ℕ)
    (ha : a ≠ 0) (good : ∀ d ∈ a :: u, d < 10)
    (high : Nat.ofDigits 10 (a :: u).reverse = X)
    (low : Nat.ofDigits 10 (a :: u) + X + 1 = 10^(a :: u).length) :
    Nat.digits 10 ((X+1)*(10^((a :: u).length+t)-1)) = block (a :: u) t := by
  let s := a :: u
  have value : Nat.ofDigits 10 (block s t) = (X+1)*(10^(s.length+t)-1) := by
    simp only [block, Nat.ofDigits_append, List.length_replicate]
    change Nat.ofDigits 10 s.reverse = X at high
    change Nat.ofDigits 10 s + X + 1 = 10^s.length at low
    rw [high, Nat.mul_sub_left_distrib, Nat.mul_one]
    apply Nat.eq_sub_of_add_eq
    rw [pow_add, ←nines t]
    nlinarith only [low]
  rw [←value]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    simp only [block, List.mem_append, List.mem_replicate, List.mem_reverse] at hd
    rcases hd with h|⟨_,rfl⟩|h
    · exact good _ h
    · decide
    · exact good _ h
  · intro h
    simpa [block, s, List.append_assoc] using ha

private def small := [2,1,8,8,1,1,8,7]
private def large := [8,8,0,1,0,0,2,0,9,0,9,9,9,9,0,0,0,0,9,0,9,7,9,9,8,9,1,1]

private theorem p_digits (t : ℕ) : Nat.digits 10 (P (28+t)) = block small (20+t) := by
  unfold P
  rw [show 28+t = 8+(20+t) by omega]
  exact block_digits 2 [1,8,8,1,1,8,7] 21881187 (20+t)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem q_digits (t : ℕ) : Nat.digits 10 (Q (28+t)) = block large t := by
  have coeff : 402217744804345175824*21881188 = 8801002090999900009097998911+1 := by decide +kernel
  unfold Q P
  rw [←Nat.mul_assoc,coeff]
  exact block_digits 8 [8,0,1,0,0,2,0,9,0,9,9,9,9,0,0,0,0,9,0,9,7,9,9,8,9,1,1]
    8801002090999900009097998911 t (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem block_succ (s : List ℕ) (t : ℕ) :
    (↑(block s (t+1)) : Multiset ℕ) = (↑(block s t) : Multiset ℕ) + {9} := by
  simp only [block, List.replicate_succ]
  change (↑s : Multiset ℕ) + ({9} + ((↑(List.replicate t 9) : Multiset ℕ) + ↑s.reverse)) =
    (↑s + ((↑(List.replicate t 9) : Multiset ℕ) + ↑s.reverse)) + {9}
  ac_rfl

/-- The competitor has exactly twenty additional zeros and retains every other digit count. -/
theorem digits_exact (k : ℕ) (hk : 28 ≤ k) :
    (↑(Nat.digits 10 (Q k)) : Multiset ℕ) =
      (↑(Nat.digits 10 (P k)) : Multiset ℕ) + Multiset.replicate 20 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [p_digits,q_digits]
  clear hk
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [← Nat.add_assoc 20 t 1, block_succ large t, block_succ small (20+t), ih]
    ac_rfl

theorem palindrome (k : ℕ) (hk : 28 ≤ k) :
    (Nat.digits 10 (Q k)).reverse = Nat.digits 10 (Q k) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [q_digits,block,List.append_assoc]

theorem between (k : ℕ) (hk : 28 ≤ k) : P k < Q k ∧ Q k < P (2*k) := by
  have big := pow_le_pow_right₀ (show 1 ≤ (10:ℕ) by decide) hk
  have x : 1 ≤ (10:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have ppos : 0 < P k := by
    apply Nat.mul_pos (by decide)
    have : 1 < (10:ℕ)^28 := by decide
    omega
  have factor : P (2*k) = (10^k+1) * P k := by
    unfold P
    rw [two_mul,pow_add]
    have h := Nat.sub_add_cancel x
    have h' : 1 ≤ (10:ℕ)^k * 10^k := Nat.mul_pos (by omega) (by omega)
    have := Nat.sub_add_cancel h'
    nlinarith
  rw [factor]
  constructor
  · simpa [Q] using Nat.mul_lt_mul_of_pos_right (show 1 < 402217744804345175824 by decide) ppos
  · apply Nat.mul_lt_mul_of_pos_right _ ppos
    have : 402217744804345175824 < (10:ℕ)^28 := by decide
    omega

/-- Greedy successor when every individual digit occurrence must survive. -/
noncomputable def next (p : ℕ) : ℕ :=
  sInf {q : ℕ | p ∣ q ∧ p < q ∧ (Nat.digits 10 q).reverse = Nat.digits 10 q ∧
    (↑(Nat.digits 10 p) : Multiset ℕ) ≤ ↑(Nat.digits 10 q)}

theorem bounds (k : ℕ) (hk : 28 ≤ k) :
    next (P k) ≤ Q k ∧ OMA.S_oeis_a342347.next (P k) ≤ Q k ∧ Q k < P (2*k) := by
  have incl : (↑(Nat.digits 10 (P k)) : Multiset ℕ) ≤ ↑(Nat.digits 10 (Q k)) := by
    rw [digits_exact k hk]; exact Multiset.le_add_right _ _
  have divis : P k ∣ Q k := ⟨402217744804345175824, Nat.mul_comm _ _⟩
  obtain ⟨lower,upper⟩ := between k hk
  refine ⟨Nat.sInf_le ⟨divis, lower, palindrome k hk, incl⟩, ?_, upper⟩
  apply Nat.sInf_le
  refine ⟨divis,lower,palindrome k hk,?_⟩
  intro d hd
  apply List.mem_toFinset.mpr
  exact Multiset.mem_of_le incl (List.mem_toFinset.mp hd)

/-- Variant of Chai Wah Wu's recursion that conserves digit multiplicity. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | n + 2 => next (a (n+1))

theorem multiplicity_disproof : ¬(∀ n : ℕ, 6 ≤ n →
    a n = 196930692 * ((10^(2^(n-3))-1)/9)) := by
  intro h
  have p8 : a 8 = P 32 := (h 8 (by decide)).trans (by decide +kernel)
  have p9 : next (a 8) = P 64 := (h 9 (by decide)).trans (by decide +kernel)
  rw [p8] at p9
  have b := bounds 32 (by decide)
  exact ((lt_of_le_of_lt b.1 b.2.2).ne p9)

end PalMultiplicity
