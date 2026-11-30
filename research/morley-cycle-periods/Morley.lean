import OMAStatements.S_oeis_a226625
namespace Morley
open OMA.S_oeis_a226625
private theorem step {k x : ℤ} (hk : Odd k) :
    (2*T k x) ≡ (if Odd x then 3 else 1)*x [ZMOD k] := by
  obtain ⟨u,hu⟩ := hk
  by_cases hx : Even x
  · have no := (Int.not_odd_iff_even.mpr hx)
    obtain ⟨v,hv⟩ := hx
    simp only [T, if_pos (show Even x from ⟨v,hv⟩), if_neg no,one_mul]
    have h : 2*(x/2)=x := by omega
    rw [h]
  · have yes : Odd x := by by_contra h; exact hx (Int.not_odd_iff_even.mp h)
    obtain ⟨v,hv⟩ := yes
    simp only [T,if_neg hx,if_pos (show Odd x from ⟨v,hv⟩)]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨1,by omega⟩

private def weight (k x : ℤ) (j : ℕ) := ((Finset.range j).filter (fun i => Odd ((T k)^[i] x))).card

private theorem track {k x : ℤ} (hk : Odd k) (j : ℕ) :
    (2:ℤ)^j*(T k)^[j] x ≡ (3:ℤ)^(weight k x j)*x [ZMOD k] := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    classical
    let y := (T k)^[j] x
    have hs := (step (x:=y) hk).mul_left ((2:ℤ)^j)
    rw [pow_succ,Function.iterate_succ_apply', mul_assoc]
    refine hs.trans ?_
    have we : weight k x (j+1) = weight k x j + (if Odd y then 1 else 0) := by
      by_cases ho : Odd y <;> simp [weight, Finset.range_add_one, Finset.filter_insert, y, ho, Finset.mem_filter] at *
    rw [we]
    rcases Classical.em (Odd y) with ho|he
    · rw [if_pos ho,if_pos ho,pow_succ]
      simpa only [y,mul_left_comm,mul_assoc,mul_comm] using ih.mul_left 3
    · simpa [he,y] using ih

theorem congruence {k x : ℤ} (hk : Odd k) (hx : OnPrimitiveCycle k x) :
    (2:ℤ)^(Function.minimalPeriod (T k) x) ≡ (3:ℤ)^(oddCount k x) [ZMOD k] := by
  let j := Function.minimalPeriod (T k) x
  have h := track (x:=x) hk j
  have ret : (T k)^[j] x=x := Function.isPeriodicPt_minimalPeriod _ _
  rw [ret] at h
  obtain ⟨_,unit⟩ := hx.2 0
  have gc : IsCoprime k x := (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using unit)).symm
  apply Int.modEq_iff_dvd.mpr
  apply gc.dvd_of_dvd_mul_left
  have hh := Int.modEq_iff_dvd.mp h
  rw [← sub_mul] at hh
  rw [mul_comm]
  exact hh

private theorem strip {k b : ℤ} {n d : ℕ} (unit : IsCoprime k b)
    (h : b^n ≡ b^(n+d) [ZMOD k]) : k ∣ b^d-1 := by
  apply (unit.pow_right (n:=n)).dvd_of_dvd_mul_left
  have hd := Int.modEq_iff_dvd.mp h
  rw [show b^n * (b^d-1) = b^(n+d)-b^n by rw [pow_add]; ring]
  exact hd

private theorem determinant_core {k : ℤ} (ko : Odd k) {lx ly mx my Δ : ℕ}
    (A : (2:ℤ)^lx ≡ 3^mx [ZMOD k]) (B : (2:ℤ)^ly ≡ 3^my [ZMOD k])
    (de : mx*ly = my*lx+Δ) (dp : 0<Δ) : k ∣ 2^Δ-1 ∧ k ∣ 3^Δ-1 := by
  have u : IsCoprime k 2 := by
    obtain ⟨a,ha⟩ := ko
    exact ⟨1,-a,by linarith⟩
  have vx : 0 < mx := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at de; omega
  have cp : IsCoprime k ((3:ℤ)^mx) := by
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp A
    obtain ⟨c,d,g⟩ := u.pow_right (n:=lx)
    exact ⟨c-d*q,d,by linear_combination g+d*hq⟩
  have v : IsCoprime k 3 := (IsCoprime.pow_right_iff vx).mp cp
  have a := (A.pow my).trans (by simpa only [← pow_mul, Nat.mul_comm mx my] using (B.pow mx).symm)
  have b := (B.symm.pow lx).trans (by simpa only [← pow_mul,Nat.mul_comm ly lx] using A.pow ly)
  constructor
  · apply strip (n:=my*lx) u
    simpa only [←pow_mul,Nat.mul_comm lx my,Nat.mul_comm ly mx,de] using a
  · apply strip (n:=my*lx) v
    simpa only [←pow_mul,de] using b

theorem obstruction {k x y : ℤ} (ko : Odd k) (hx : OnPrimitiveCycle k x)
    (hy : OnPrimitiveCycle k y) (Δ : ℕ) (dp : 0<Δ)
    (de : oddCount k x * Function.minimalPeriod (T k) y
        = oddCount k y * Function.minimalPeriod (T k) x + Δ) :
    k ∣ (2:ℤ)^Δ-1 ∧ k ∣ (3:ℤ)^Δ-1 :=
  determinant_core ko (congruence ko hx) (congruence ko hy) de dp

end Morley
#print axioms Morley.obstruction
