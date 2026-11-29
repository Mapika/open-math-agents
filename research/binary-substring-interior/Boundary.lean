import Interior

namespace SigristSubstring
open OMA.S_oeis_a316994

private theorem x_le_S (n : ℕ) : x n ≤ S n := by
  by_cases hn : n = 0
  · subst n
    exact (step_spec 0).2.2.2 1 (by decide) (by decide) (by decide) |>.trans (by decide)
  have hs : 2 ≤ S n := strict_S.monotone (show 0≤n by omega)
  have hu : S n ∉ terms n := by
    rintro h
    rcases mem_terms.mp h with he|⟨i,hi,hx⟩
    · have hbig : S 0 < S n := strict_S (by omega)
      change 2 < S n at hbig
      omega
    · have hle := strict_S.monotone (Nat.succ_le_of_lt hi)
      have ho : 2 ≤ S i := strict_S.monotone (show 0 ≤ i by omega)
      rw [S_succ,hx] at hle
      omega
  apply (step_spec n).2.2.2 (S n) (by omega) hu
  apply List.IsSuffix.isInfix
  apply List.reverse_prefix.mp
  apply (prefix_iff (by omega)).2
  exact ⟨1,by simp; omega⟩

/-- If the step crosses a power of two, every occurrence of the new term's digits
ends at the high end of the new sum. In particular this step necessarily has a prefix match. -/
theorem crossing_forces_prefix (n j : ℕ) (lo : S n < 2^j) (hi : 2^j ≤ S (n+1))
    (low high : List ℕ)
    (h : low ++ Nat.digits 2 (x n) ++ high = Nat.digits 2 (S (n+1))) : high = [] := by
  by_contra hn
  have xp := x_le_S n
  have hpow := Nat.two_pow_pos j
  have up : S (n+1) < 2^(j+1) := by rw [S_succ,pow_succ]; omega
  have hlen := (Nat.digits_length_le_iff (by decide : 1<2) (S (n+1))).2 up
  rw [←h] at hlen
  simp only [List.length_append] at hlen
  have hl : 0 < high.length := List.length_pos_iff.mpr hn
  let m := low.length + (Nat.digits 2 (x n)).length
  have hm : m ≤ j := by dsimp[m]; omega
  let P := Nat.ofDigits 2 low
  let Q := Nat.ofDigits 2 high
  let V := 2^m
  let R := Nat.ofDigits 2 (low ++ Nat.digits 2 (x n))
  have hel := congrArg (Nat.ofDigits 2) h
  rw [Nat.ofDigits_append, List.length_append, Nat.ofDigits_digits] at hel
  change R + V*Q = S (n+1) at hel
  have Rlo : x n ≤ R := by
    dsimp [R]
    rw [Nat.ofDigits_append,Nat.ofDigits_digits]
    have hmul := Nat.mul_le_mul_right (x n) (Nat.one_le_pow low.length 2 (by decide)); rw [Nat.one_mul] at hmul; omega
  have Rhi : R < V := by simpa only [R,V,m,List.length_append,Nat.zero_add] using Nat.ofDigits_lt_base_pow_length' (b:=0) (l:=low ++ Nat.digits 2 (x n)) (by
    intro v hv
    apply Nat.digits_lt_base (by decide : 1 < 2)
    rw [← h]
    exact List.mem_append_left _ hv)
  have vpos : 0 < V := Nat.two_pow_pos m
  obtain ⟨w,hw⟩ := Nat.pow_dvd_pow 2 hm
  have hv : V*Q ≤ S n := by rw [S_succ] at hel; omega
  have lt : Q < w := by
    by_contra! he
    have he' := Nat.mul_le_mul_left V he
    change 2^j = V*w at hw
    omega
  have up' := Nat.mul_le_mul_left V (Nat.succ_le_of_lt lt)
  change 2^j = V*w at hw
  rw [Nat.mul_succ] at up'
  omega

theorem many_prefix_steps : ∀ N, ∃ n ≥ N, bin (x n) <+: bin (S (n+1)) := by
  classical
  intro N
  let k := S N + 2
  have hlt : S N < 2^k := by have := Nat.lt_pow_self (n:=k) (a:=2) (by decide); dsimp[k] at *; omega
  have ex : ∃ i, 2^k ≤ S i := ⟨_,strict_S.id_le _⟩
  have htop := Nat.find_spec ex
  have far : N < Nat.find ex := by by_contra! hle; have := strict_S.monotone hle; omega
  let n := Nat.find ex - 1
  have he : Nat.find ex = n+1 := by dsimp[n]; omega
  have hpre : S n < 2^k := lt_of_not_ge (Nat.find_min ex (m:=n) (by omega))
  rw [he] at htop
  obtain ⟨a,b,hab⟩ := (step_spec n).2.2.1
  rw [← S_succ] at hab
  have := crossing_forces_prefix n k hpre htop a b hab
  subst b
  refine ⟨n,by omega,List.reverse_prefix.mpr ⟨a,?_⟩⟩
  simpa using hab

end SigristSubstring
