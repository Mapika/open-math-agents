import FourLetterWords

/-! STATUS: KNOWN

The neighboring Apéry expression for Peter Bala's A177316 identity.
Here the already proved word-count formula is specialized and telescoped.
-/

namespace FourLetterRuns

def apery (n : ℕ) := ∑ j ∈ Finset.range (n+1), (n.choose j * (n+j).choose j)^2
private def summand (n j : ℕ) := n.choose j*(n+j).choose j

private theorem sumPair (m j : ℕ) :
    summand (m+1) j + summand m j = 2*z m j := by
  cases j with
  | zero => simp [summand,z]
  | succ j =>
    let q := m+1+j
    have d : q.choose (j+1) * (j+1) = q.choose j*(m+1) := by
      rw [Nat.choose_succ_right_eq,show q-j=m+1 by dsimp [q]; omega]
    have s := Nat.add_one_mul_choose_eq m j
    have cross : (m+1).choose (j+1)*q.choose j = m.choose j*q.choose (j+1) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < j+1 by omega)
      calc
        _ = q.choose j*((m+1).choose (j+1)*(j+1)) := by ring
        _ = m.choose j*(q.choose j*(m+1)) := by rw [←s]; ring
        _ = _ := by rw [←d]; ring
    unfold summand z
    rw [show m+(j+1)=q by dsimp [q]; omega]
    change (m+1).choose (j+1)*(q+1).choose (j+1)+m.choose (j+1)*q.choose (j+1) = _
    rw [Nat.choose_succ_succ' q j]
    rw [Nat.choose_succ_succ' m j] at cross ⊢
    nlinarith only [cross]

private def prev (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => u m j

private theorem telescoping (m j : ℕ) :
    summand (m+1) j ^2 + summand m j ^2 + u m j ^2 =
      3*z m j ^2 + prev m j ^2 := by
  have e := sumPair m j
  have prod : summand (m+1) j * summand m j = z m j * u m j := by
    unfold summand u z
    ring
  have decomp : z m j = u m j + prev m j := by
    cases j with
    | zero => simpa [prev] using z_zero m
    | succ j => simpa [prev,add_comm] using z_succ m j
  have sq := congrArg (·^2) e
  have sq' := congrArg (·^2) decomp
  have mixed := congrArg (· * u m j) decomp
  nlinarith only [prod,sq,sq',mixed]

theorem apery_identity (m : ℕ) :
    apery (m+1) + apery m = 3*∑ j ∈ Finset.range (m+2), z m j^2 := by
  have h := Finset.sum_congr (s₁ := Finset.range (m+2)) rfl (fun j _ => telescoping m j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have a0 : (∑ j ∈ Finset.range (m+2), summand m j^2) = apery m := by
    rw [Finset.sum_range_succ]
    simp [summand,apery]
  have step : (∑ j ∈ Finset.range (m+2), prev m j^2) = ∑ j ∈ Finset.range (m+2), u m j^2 := by
    rw [Finset.sum_range_succ' (fun j => prev m j^2),Finset.sum_range_succ (fun j => u m j^2)]
    simp [prev,u]
  rw [a0,step] at h
  exact Nat.add_right_cancel h
end FourLetterRuns

/-- Both forms of Bala's formula agree on every positive index. -/
theorem FourLetterRuns.word_apery_of_binomial
    (count : type_of% @OMA.S_oeis_a177316.main) (m : ℕ) :
    3*OMA.S_oeis_a177316.a177316 (m+1) = FourLetterRuns.apery (m+1)+FourLetterRuns.apery m := by
  rw [FourLetterRuns.apery_identity,count]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show m+1+j-1 = m+j by omega]
  simp [FourLetterRuns.z,mul_pow]

theorem FourLetterRuns.word_apery (n : ℕ) (hn : 0 < n) :
    3*OMA.S_oeis_a177316.a177316 n = FourLetterRuns.apery n + FourLetterRuns.apery (n-1) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  exact FourLetterRuns.word_apery_of_binomial OMA.solution m

#print axioms FourLetterRuns.word_apery
