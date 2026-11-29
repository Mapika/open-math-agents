import OMAStatements.S_oeis_a306861

/-!
# A finite set of auxiliary divisors for repunit sandwiches

Chai Wah Wu's 2015 paper arXiv:1503.08883, §2, gives a sufficient repunit
period test for a fixed center; its Theorem 6 includes the center 11. The
example at the center 37 in A306861 uses 3, 13 and 37. For any fixed finite
set of auxiliary primes, even allowing the center as another prime divisor
permits only finitely many prime centers. The result concerns a method for
certifying compositeness. The unrestricted infinitude conjecture remains open.
-/

namespace SandwichCovers
open OMA.S_oeis_a306861

private theorem rep_id (k : ℕ) : 9*repunit k+1 = 10^k := by
  have h := (show (10 : ℕ) ≡ 1 [MOD 9] by decide).pow k
  have hm : 10^k % 9 = 1 := by simpa [Nat.ModEq] using h
  have := Nat.mod_add_div (10^k) 9
  rw [hm] at this
  unfold repunit
  omega

private theorem rep_double (k : ℕ) : repunit (2*k)=(10^k+1)*repunit k := by
  have h := rep_id (2*k)
  rw [two_mul,pow_add,←rep_id k] at h
  rw [←rep_id k,two_mul k]
  nlinarith

private theorem exterior (q k p : ℕ) (hr : q ∣ repunit k) : q ∣ wrap k p ↔ q ∣ p := by
  have e : wrap k p = p+repunit k*(10^((Nat.digits 10 p).length+k)+9*p+1) := by
    rw [wrap,←rep_id k]
    ring
  rw [e, ←Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hr _)]

private theorem no_base (q k p : ℕ) (hq : q.Prime) (hqten : q ∣ 10) (hk : 0<k) :
    ¬ q ∣ wrap k p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hR := rep_id (t+1)
  rw [pow_succ] at hR
  have diff : repunit (t+1) = 10*repunit t+1 := by have := rep_id t; omega
  have form : wrap (t+1) p =
      10*(repunit (t+1)*10^((Nat.digits 10 p).length+t)+p*10^t+repunit t)+1 := by
    rw [wrap,←Nat.add_assoc,pow_succ,pow_succ]
    linear_combination diff
  rw [form,←Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hqten _)]
  exact hq.not_dvd_one

/-- Two wrapping lengths suffice to bound a common prime center divisor. -/
theorem two_lengths (p k : ℕ) (hp : p.Prime) (h₁ : p ∣ wrap k p) (h₂ : p ∣ wrap (2*k) p) :
    p ∣ 10^(2*k)-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let X := (10:ZMod p)^k
  let D := (10:ZMod p)^(Nat.digits 10 p).length
  let R : ZMod p := repunit k
  have rid : 9*R+1=X := by
    simpa [R,X] using congrArg ((↑) : ℕ → ZMod p) (rep_id k)
  have A := (ZMod.natCast_eq_zero_iff (wrap k p) p).mpr h₁
  have B := (ZMod.natCast_eq_zero_iff (wrap (2*k) p) p).mpr h₂
  simp only [wrap, pow_add, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ZMod.natCast_self,zero_mul,add_zero] at A B
  change R*(D*X)+R=0 at A
  rw [rep_double] at B
  push_cast at B
  rw [two_mul k,pow_add] at B
  change (X+1)*R*(D*(X*X))+(X+1)*R=0 at B
  have e : (X^2-1)*R=0 := by linear_combination X*(X+1)*A-B
  have Xsq : X^2=1 := by
    rcases mul_eq_zero.mp e with q|q
    · exact sub_eq_zero.mp q
    · simp [q] at rid
      rw [←rid]; norm_num
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_sub (one_le_pow₀ (by decide : 1≤(10:ℕ)) : 1 ≤ (10:ℕ)^(2*k)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm 2 k,pow_mul]
  exact sub_eq_zero.mpr Xsq

/-- A period for all the auxiliary primes different from 2 and 5. -/
private theorem rep_period (q L : ℕ) (hq : q.Coprime 10) (hL : (9*q).totient ∣ L) :
    q ∣ repunit L := by
  obtain ⟨u,rfl⟩ := hL
  have cop : Nat.Coprime 10 (9*q) := (by decide : Nat.Coprime 10 9).mul_right hq.symm
  have H := (Nat.ModEq.pow_totient cop).pow u
  rw [one_pow,←pow_mul] at H
  have e := (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1≤(10:ℕ)))).mp H.symm
  have diff : (10:ℕ)^((9*q).totient*u)-1=9*repunit ((9*q).totient*u) := by have := rep_id ((9*q).totient*u); omega
  rw [diff] at e
  exact Nat.dvd_of_mul_dvd_mul_left (by decide) e

theorem forced_divisor (S : Finset ℕ) (L p : ℕ) (hL : 0<L) (hp : p.Prime) (out : p∉S)
    (periods : ∀ q ∈ S, q.Prime → q.Coprime 10 → q ∣ repunit L)
    (cover : ∀ k : ℕ, 1≤k → ∃ q ∈ insert p S, q.Prime ∧ q ∣ wrap k p) :
    p ∣ 10^(2*L)-1 := by
  have must (k : ℕ) (hk : 0<k) (hper : ∀ q ∈ S, q.Prime → q.Coprime 10 → q ∣ repunit k) :
      p ∣ wrap k p := by
    obtain ⟨q,hq,hprime,hdiv⟩ := cover k hk
    rcases Finset.mem_insert.mp hq with rfl|hs
    · exact hdiv
    · by_contra
      by_cases ht : q ∣ 10
      · exact no_base q k p hprime ht hk hdiv
      · have cop := hprime.coprime_iff_not_dvd.mpr ht
        have qp := (exterior q k p (hper q hs hprime cop)).mp hdiv
        have eq := (Nat.dvd_prime hp).mp qp |>.resolve_left hprime.ne_one
        exact out (eq ▸ hs)
  apply two_lengths p L hp (must L hL periods)
  apply must (2*L) (by omega)
  intro q hs h cop
  rw [rep_double]
  exact dvd_mul_of_dvd_right (periods q hs h cop) _

/-- Finiteness even when the allowed divisors include the prime center itself. -/
theorem finite_centers (S : Finset ℕ) : {p : ℕ | p.Prime ∧
    ∀ k : ℕ, 1≤k → ∃ q ∈ insert p S, q.Prime ∧ q ∣ wrap k p}.Finite := by
  let L := (9*(1+S.sup id)).factorial
  have pos : 0<L := Nat.factorial_pos _
  have per (q : ℕ) (hs : q∈S) (hq : q.Prime) (_ : q.Coprime 10) : (9*q).totient ∣ L := by
    apply Nat.dvd_factorial (Nat.totient_pos.mpr (Nat.mul_pos (by decide) hq.pos))
    exact (Nat.totient_le _).trans (Nat.mul_le_mul_left 9
      (by have := Finset.le_sup (f:=id) hs; change q ≤ S.sup id at this; omega))
  refine ((S.finite_toSet).union (Set.finite_Iic (10^(2*L)-1))).subset ?_
  rintro p ⟨hp,cover⟩
  by_cases hs : p∈S
  · exact Or.inl hs
  · apply Or.inr
    apply Nat.le_of_dvd _ (forced_divisor S L p pos hp hs (fun q h hq hc => rep_period q L hc (per q h hq hc)) cover)
    have : 1 < (10:ℕ)^(2*L) := Nat.one_lt_pow (by omega) (by decide)
    omega

private theorem rep_add (k L : ℕ) : repunit (k+L)=repunit k+10^k*repunit L := by
  have h := rep_id (k+L)
  rw [pow_add,←rep_id k,←rep_id L] at h
  rw [←rep_id k]
  nlinarith

private theorem shift (q k L p : ℕ) (h : q ∣ repunit L) :
    wrap (k+L) p ≡ wrap k p [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  have r := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have x : (10:ZMod q)^L=1 := by
    simpa [r] using (congrArg ((↑) : ℕ → ZMod q) (rep_id L)).symm
  simp [wrap,rep_add, pow_add,r,x]

private theorem repeat_shift (q p r m : ℕ) (h : q ∣ repunit 6) (hr : q ∣ wrap r p) :
    q ∣ wrap (r+6*m) p := by
  induction m with
  | zero => simpa using hr
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ((shift q (r+6*m) 6 p h).dvd_iff (dvd_refl q)).mpr ih

private theorem sample_orders {p : ℕ} (hp : p.Prime) (hd : p ∣ 10^(2*6)-1) :
    p ∈ ({3,7,11,13,37,101,9901} : Finset ℕ) := by
  rw [show (10:ℕ)^(2*6)-1=3*3*3*7*11*13*37*101*9901 by decide] at hd
  simp only [hp.dvd_mul] at hd
  simp only [Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 7),
    Nat.dvd_prime (by decide : Nat.Prime 11), Nat.dvd_prime (by decide : Nat.Prime 13),
    Nat.dvd_prime (by decide : Nat.Prime 37), Nat.dvd_prime (by decide : Nat.Prime 101),
    Nat.dvd_prime (by norm_num : Nat.Prime 9901), hp.ne_one,false_or] at hd
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem uncovered {p k : ℕ} (hk : 1 ≤ k)
    (test : ¬ ∃ q ∈ insert p ({3,13} : Finset ℕ), q ∣ wrap k p)
    (cover : ∀ r : ℕ, 1 ≤ r → ∃ q ∈ insert p ({3,13} : Finset ℕ), q.Prime ∧ q ∣ wrap r p) :
    False := by
  obtain ⟨q,hs,_,hq⟩ := cover k hk
  exact test ⟨q,hs,hq⟩

/-- Exactly the two known centers are possible with the two auxiliary primes of the source's 37 example. -/
theorem exact_three_thirteen (p : ℕ) :
    (p.Prime ∧ ∀ k : ℕ, 1 ≤ k → ∃ q ∈ insert p ({3,13} : Finset ℕ), q.Prime ∧ q ∣ wrap k p) ↔
      p = 11 ∨ p = 37 := by
  constructor
  · rintro ⟨hp,cover⟩
    have h : p ∈ ({3,7,11,13,37,101,9901} : Finset ℕ) := by
      by_cases hS : p ∈ ({3,13} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢
        tauto
      · apply sample_orders hp
        apply forced_divisor {3,13} 6 p (by decide) hp hS _ cover
        intro q hq _ _
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl <;> decide
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (uncovered (k := 1) (by decide) (by decide +kernel) cover).elim
    · exact (uncovered (k := 3) (by decide) (by decide +kernel) cover).elim
    · exact Or.inl rfl
    · exact (uncovered (k := 2) (by decide) (by decide +kernel) cover).elim
    · exact Or.inr rfl
    · exact (uncovered (k := 6) (by decide) (by decide +kernel) cover).elim
    · exact (uncovered (k := 3) (by decide) (by decide +kernel) cover).elim
  · intro h
    have table : ∀ r : Fin 6, ∃ q ∈ insert p ({3,13} : Finset ℕ),
        q.Prime ∧ q ∣ wrap r p ∧ q ∣ repunit 6 := by
      rcases h with rfl|rfl <;> decide +kernel
    refine ⟨by rcases h with rfl|rfl <;> decide, ?_⟩
    intro k _
    obtain ⟨q,hs,hprime,hr,hperiod⟩ := table ⟨k%6, Nat.mod_lt _ (by decide)⟩
    refine ⟨q,hs,hprime,?_⟩
    simpa only [Nat.mod_add_div] using repeat_shift q p (k%6) (k/6) hperiod hr

end SandwichCovers
