import OMAStatements.S_oeis_a047837

/-! An exact maximizing index for the Keith–McCranie bound in Honaker's problem. -/

namespace HonakerKeith
open OMA.S_oeis_a047837

private theorem twice_t (a : ℕ) : 2 * t a = a*(a+1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self _))

private theorem rat_t (a : ℕ) : (t a : ℚ) = (a:ℚ)*(a+1)/2 := by
  have H : (2:ℚ) * t a = (a:ℚ)*(a+1) := by exact_mod_cast twice_t a
  linarith

private def weight (n m : ℕ) : ℚ :=
  let u : ℚ := 2*(n:ℚ)+1
  (m*(u-m)^2+2*(u-m))/8

private theorem index_weight (n r : ℕ) (hr : 1≤r) (hrn : r≤n) :
    (t (t n-t (r-1)) : ℚ) / (n-r+1:ℕ) = weight n (n-r+1) := by
  have htr : t (r-1) ≤ t n := by
    unfold t
    gcongr <;> omega
  have hne : ((n-r+1:ℕ):ℚ) ≠ 0 := by positivity
  rw [rat_t, Nat.cast_sub htr, rat_t, rat_t]
  unfold weight
  field_simp [hne]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub hr,Nat.cast_sub hrn]
  ring

private theorem diff (n m : ℕ) :
    8*(weight n (m+1)-weight n m) =
      (2*(n:ℚ)-m)*(2*n-3*m)-m-2 := by
  simp only [weight,Nat.cast_add,Nat.cast_one]
  ring

private theorem up (n m : ℕ) (hm : m<n) (hl : 3*m<2*n) :
    weight n m ≤ weight n (m+1) := by
  have h1 : (1:ℚ) ≤ 2*(n:ℚ)-3*m := by
    have h : 1+3*(m:ℚ) ≤ 2*n := by exact_mod_cast (show 1+3*m ≤ 2*n by omega)
    linarith
  have h2 : (m:ℚ)+2 ≤ 2*n-m := by
    have h : (m:ℚ)+1 ≤ n := by exact_mod_cast (show m+1≤n by omega)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(n:ℚ)-m by linarith [Nat.cast_nonneg (α:=ℚ) m])
  linarith [diff n m]

private theorem down (n m : ℕ) (hm : m≤n) (hl : 2*n≤3*m) :
    weight n (m+1) ≤ weight n m := by
  have h1 : 2*(n:ℚ) ≤ 3*m := by exact_mod_cast hl
  have h2 : (m:ℚ) ≤ n := by exact_mod_cast hm
  have h := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*(n:ℚ)-m)
    (by linarith : 2*(n:ℚ)-3*m ≤ 0)
  linarith [diff n m]

private theorem best (n m : ℕ) (hm : m≤n) : weight n m ≤ weight n (n-n/3) := by
  let b := n-n/3
  change weight n m ≤ weight n b
  by_cases h : m≤b
  · have hup (j : ℕ) (hj : m≤j) (hb : j≤b) : weight n m ≤ weight n j := by
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        apply (ih (by omega)).trans (up n j ?_ ?_) <;> dsimp [b] at hb <;> omega
    exact hup b h le_rfl
  · have hdn (j : ℕ) (hj : b≤j) (hn : j≤n) : weight n j ≤ weight n b := by
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        apply (down n j (by omega) ?_).trans (ih (by omega))
        dsimp [b] at hj
        omega
    exact hdn m (by omega) hm

/-- In Keith's maximum it suffices to use the rows of lengths strictly greater than n/3. -/
theorem exact_max (n : ℕ) (hn : 1≤n) : A047873 n =
    ⌈(t (t n-t (n/3)) : ℚ) / (n-n/3:ℕ)⌉₊ := by
  by_cases h : n=1
  · subst n; norm_num [A047873,t]
  have hr : n/3+1∈Finset.Icc 1 (n-1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hcast : n-(n/3+1)+1=n-n/3 := by omega
  rw [A047873,if_neg h]
  apply le_antisymm
  · apply Finset.sup_le
    intro r hmem
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hmem
    apply Nat.ceil_mono
    rw [index_weight n r h1 (by omega)]
    have e := index_weight n (n/3+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel,hcast] at e
    rw [e]
    exact best n _ (by omega)
  · convert Finset.le_sup (f:=fun r => ⌈(t (t n-t (r-1)) : ℚ) / (n-r+1:ℕ)⌉₊) hr using 1
    simp [hcast]

end HonakerKeith
