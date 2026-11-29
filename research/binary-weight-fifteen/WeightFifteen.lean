import Mathlib

/-!
STATUS: NEW — The weight-15 case of Conjecture 1 of Aloui, Jamet, Kaneko,
Kopecki, Popoli and Stoll, *On the binary digits of n and n²* (2022).

Their numerical search supplies the weight-15 example reproduced at shift 41.
Separating its two blocks gives an infinite family at every shift at least 59.
-/

namespace WeightFifteen

private abbrev A : ℕ := 524289
private abbrev B : ℕ := 275414254593

def member (t : ℕ) : ℕ := A + 2^t * B

private theorem block_sum (a b t : ℕ) (h : (Nat.digits 2 a).length ≤ t) (hb : 0 < b) :
    (Nat.digits 2 (a + 2^t * b)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  have ha := Nat.digits_append_zeroes_append_digits (n := a)
    (k := t - (Nat.digits 2 a).length) (b := 2) (by decide) hb
  rw [show (Nat.digits 2 a).length + (t - (Nat.digits 2 a).length) = t by omega] at ha
  rw [← ha]
  simp

theorem member_spec (t : ℕ) (ht : 59 ≤ t) :
    Odd (member t) ∧ (Nat.digits 2 (member t)).sum = 15 ∧
      (Nat.digits 2 (member t ^ 2)).sum = 15 := by
  have hA : (Nat.digits 2 A).length ≤ 59 := by decide
  have hAA : (Nat.digits 2 (A^2)).length ≤ 59 := by decide
  have hAB : (Nat.digits 2 (2*A*B)).length ≤ 59 := by decide
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = u+1 := ⟨t-1, by omega⟩
    exact ⟨262144 + 2^u*B, by unfold member; rw [pow_succ]; ring⟩
  · rw [member, block_sum A B t (hA.trans ht) (by decide)]
    decide
  · rw [show member t ^ 2 = A^2 + 2^t * ((2*A*B) + 2^t * B^2) by unfold member; ring]
    rw [block_sum _ _ t (hAA.trans ht) (by positivity),
        block_sum _ _ t (hAB.trans ht) (by decide)]
    decide

theorem member_strictMono : StrictMono member := by
  apply strictMono_nat_of_lt_succ
  intro t
  unfold member
  rw [pow_succ]
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_right _ (by decide : 0 < B)
  have hp : 0 < (2:ℕ)^t := by positivity
  omega

theorem infinite_weight_fifteen :
    {n : ℕ | Odd n ∧ (Nat.digits 2 n).sum = 15 ∧ (Nat.digits 2 (n^2)).sum = 15}.Infinite := by
  let f (u : ℕ) := member (u+59)
  have hmono : StrictMono f := fun _ _ h => member_strictMono (Nat.add_lt_add_right h 59)
  apply (Set.infinite_range_of_injective hmono.injective).mono
  rintro _ ⟨u,rfl⟩
  exact member_spec _ (by omega)

#print axioms infinite_weight_fifteen

end WeightFifteen
