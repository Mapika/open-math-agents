import Mathlib

namespace ElevenOdd
private theorem seed_reduce {p t m : ℕ} (ht : (2 : ZMod p)^t = 1)
    (h : p ∣ 2^m + 1) : (2 : ZMod p)^(m%t) + 1 = 0 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hpow : (2 : ZMod p)^m = (2 : ZMod p)^(m%t) := calc
    _ = (2 : ZMod p)^(m%t + t*(m/t)) := congrArg _ (Nat.mod_add_div m t).symm
    _ = _ := by rw [pow_add,pow_mul,ht,one_pow,mul_one]
  rwa [hpow] at hz

theorem no_five_seed {m : ℕ} (hm : m%2=1) : ¬5∣2^m+1 := by
  intro hd
  have h := seed_reduce (t:=4) (by decide +kernel) hd
  have hr : m%4=1 ∨ m%4=3 := by omega
  rcases hr with hh|hh <;> rw [hh] at h <;> revert h <;> decide

theorem no_eleven_seed {m : ℕ} (hm : ¬5∣m) : ¬11∣2^m+1 := by
  intro hd
  have h := seed_reduce (t:=10) (by decide +kernel) hd
  have tab : ∀ i : Fin 10, (2 : ZMod 11)^i.val+1=0 → i.val=5 := by decide +kernel
  have h5 := tab ⟨m%10,by omega⟩ h
  change m%10=5 at h5
  omega

theorem no_twentythree_seed (m : ℕ) : ¬23∣2^m+1 := by
  intro hd
  have h := seed_reduce (t:=11) (by decide +kernel) hd
  have tab : ∀ i : Fin 11, (2 : ZMod 23)^i.val+1≠0 := by decide +kernel
  exact tab ⟨m%11,by omega⟩ h
theorem no_residue_seed {q m : ℕ} (hq : q.Prime)
    (hr : q % 24 = 5 ∨ q % 24 = 23) (hm : m % 2 = 1) : ¬ q ∣ 2^m+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have he : (2 : ZMod q)^m = -1 := eq_neg_of_add_eq_zero_left hz
  have hp2 : q ≠ 2 := by omega
  rcases hr with h5 | h7
  · have hns : ¬IsSquare (2 : ZMod q) := fun hs => by
      have := (ZMod.exists_sq_eq_two_iff hp2).mp hs
      omega
    have hms : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hχ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0))).mpr hms
    rw [← he, map_pow, quadraticChar_neg_one_iff_not_isSquare.mpr hns, (Nat.odd_iff.mpr hm).neg_one_pow] at hχ
    omega
  · have hs : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hp2).mpr (by omega)
    have ht := hs.pow m
    rw [he] at ht
    have := ZMod.exists_sq_eq_neg_one_iff.mp ht
    omega
end ElevenOdd
