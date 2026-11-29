import OMAStatements.S_oeis_a339932

namespace Cestnik
open OMA.S_oeis_a339932

private theorem tlen (k : ℕ) : (table k).length = k+5 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [table, extend, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem stable (k d i : ℕ) (hi : i < k+5) :
    (table (k+d)).getD i 0 = (table k).getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((table (k+d))++[_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [tlen]; omega)]
    exact ih

private theorem read_cell (k i : ℕ) (hi : i < k+5) : (table k).getD i 0 = a (i+1) := by
  unfold a
  rw [Nat.add_sub_cancel, ← stable k (i+1) i hi, Nat.add_comm k (i+1)]
  exact stable (i+1) k i (by omega)

theorem initial {t : ℕ} (ht : 1 ≤ t) (h : t ≤ 5) : a t = 0 := by
  interval_cases t <;> rfl

def parent (t : ℕ) := max 1 (t-5-a (t-1)^2)

theorem parent_pos (t : ℕ) : 0 < parent t := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)

theorem parent_lt {t : ℕ} (ht : 6 ≤ t) : parent t < t := by unfold parent; omega

theorem recurrence {t : ℕ} (ht : 6 ≤ t) : a t = a (parent t)+1 := by
  let k := t-6
  have e : t=k+6 := by dsimp [k]; omega
  have hc := read_cell (k+1) (k+5) (by omega)
  rw [show k+5+1=t by omega] at hc
  rw [← hc]
  change ((table k)++[_]).getD (k+5) 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [tlen]), tlen]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have ha : (table k).getLastD 0 = a (t-1) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD, tlen, read_cell k _ (by omega)]
    congr 1; omega
  rw [ha]
  rw [read_cell k _ (by omega)]
  unfold parent
  congr 2
  omega

private theorem edge_bound {t : ℕ} (_ht : 6 ≤ t) : t ≤ parent t + (5+a (t-1)^2) := by
  unfold parent
  omega

theorem first_higher (k : ℕ) : ∃ t, 1 ≤ t ∧ t ≤ 6+k*(5+k^2) ∧ a t = k+1 := by
  by_contra! hn
  let B := 6+k*(5+k^2)
  have bounded : ∀ t, 1 ≤ t → t ≤ B → a t ≤ k := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hp hb
      by_cases ht : t ≤ 5
      · rw [initial hp ht]; omega
      have hr := recurrence (t:=t) (by omega)
      have hh := ih (parent t) (parent_lt (by omega)) (parent_pos _) (by have := parent_lt (t:=t) (by omega); omega)
      have hne := hn t hp hb
      omega
  have reach : ∀ t, 1 ≤ t → t ≤ B → t ≤ 5 + a t * (5+k^2) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hp hb
      by_cases ht : t ≤ 5
      · omega
      have ht' : 6 ≤ t := by omega
      have hr := recurrence ht'
      have hh := ih (parent t) (parent_lt ht') (parent_pos _) (by have := parent_lt ht'; omega)
      have hs := Nat.pow_le_pow_left (bounded (t-1) (by omega) (by omega)) 2
      have he := edge_bound ht'
      rw [hr, Nat.succ_mul]
      omega
  have hb0 : 1 ≤ B := by dsimp [B]; omega
  have h1 := reach B hb0 le_rfl
  have h2 := Nat.mul_le_mul_right (5+k^2) (bounded B hb0 le_rfl)
  dsimp [B] at h1 h2
  omega

/-- A uniform bound for positive single-step increments up to n gives a sharp upper
cube-root envelope. The assumption is vacuous before the first increment. -/
theorem upper_cube (n D : ℕ) (hn : 0 < n)
    (hD : ∀ t, 2 ≤ t → t ≤ n → a t ≤ a (t-1)+D) :
    (a n-D)^3 ≤ 3*n := by
  have aux : ∀ t, 0 < t → t ≤ n → (a t-D)^3 ≤ 3*t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hp hb
      by_cases small : t ≤ 5
      · simp [initial hp small]
      have ht : 6 ≤ t := by omega
      have hfirst := hD 6 (by decide) (by omega)
      change a 6 ≤ a 5+D at hfirst
      have hz : a 5 = 0 := rfl
      have ho : a 6 = 1 := rfl
      have hDpos : 1 ≤ D := by omega
      by_cases trivial_bound : a t ≤ D
      · simp [Nat.sub_eq_zero_of_le trivial_bound]
      have hr := recurrence ht
      have hpos : 0 < a (parent t) := by omega
      have hpar := parent_lt ht
      have hparpos := parent_pos t
      have hbase : 5 < parent t := by
        by_contra! h
        have hz' := initial hparpos h
        omega
      have hlen : t = parent t + (5+a (t-1)^2) := by
        unfold parent at hbase ⊢; omega
      have hdiff := hD t (by omega) hb
      have ih' := ih (parent t) hpar hparpos (by omega)
      let q := a (parent t)-D
      have he : a t-D=q+1 := by dsimp [q]; omega
      have hw : q+1 ≤ a (t-1) := by omega
      have hw2 := Nat.pow_le_pow_left hw 2
      rw [he]
      change q^3 ≤ 3*parent t at ih'
      nlinarith
  exact aux n hn le_rfl

/-- Downward single-step increments give the complementary finite lower envelope. -/
theorem lower_cube (n D : ℕ) (hn : 0 < n)
    (hD : ∀ t, 2 ≤ t → t ≤ n → a (t-1) ≤ a t+D) :
    3*n ≤ (a n+D+3)^3 := by
  have aux : ∀ t, 0 < t → t ≤ n → 3*t ≤ (a t+D+3)^3 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hp hb
      by_cases hs : t ≤ 5
      · have hpow := Nat.pow_le_pow_left (show 3 ≤ a t+D+3 by omega) 3
        norm_num at hpow
        omega
      have ht : 6 ≤ t := by omega
      have hpar := parent_lt ht
      have ih' := ih (parent t) hpar (parent_pos t) (by omega)
      have hlen := edge_bound ht
      have hd2 := Nat.pow_le_pow_left (hD t (by omega) hb) 2
      rw [recurrence ht] at hd2 ⊢
      let u := a (parent t)+D
      have e : a (parent t)+1+D = u+1 := by dsimp [u]; omega
      rw [e] at hd2 ⊢
      change 3*parent t ≤ (u+3)^3 at ih'
      calc
        3*t ≤ (u+3)^3+3*(5+(u+1)^2) := by omega
        _ ≤ (u+1+3)^3 := by nlinarith
  exact aux n hn le_rfl

end Cestnik
