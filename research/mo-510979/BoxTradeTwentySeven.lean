import BoxTradeLowerBound

/-!
# A covering schedule at order 27

The chronological schedule covers all 729 box-token incidences in 352 trades.
Counting incidences gives the lower bound of 351 trades.
Source: https://mathoverflow.net/questions/510979
-/

namespace OMA.S_mo_510979

private def trade (a b : Fin 27) (h : a ≠ b := by decide) : Trade 27 := ⟨a, b, h⟩

private def schedule27 : List (Trade 27) :=
  [trade 21 25, trade 2 4, trade 2 3, trade 14 18, trade 14 16, trade 21 24, trade 21 26,
   trade 0 26, trade 3 7, trade 1 5, trade 1 10, trade 6 10, trade 9 10, trade 8 9,
   trade 9 11, trade 11 13, trade 12 13, trade 13 15, trade 16 23, trade 17 19, trade 17 20,
   trade 24 26, trade 0 2, trade 3 4, trade 14 15, trade 16 18, trade 17 23, trade 24 25,
   trade 21 25, trade 22 25, trade 20 25, trade 19 20, trade 0 26, trade 2 4, trade 12 15,
   trade 12 13, trade 8 12, trade 8 11, trade 6 8, trade 6 9, trade 5 6, trade 5 10,
   trade 1 5, trade 5 7, trade 3 7, trade 14 18, trade 16 23, trade 17 19, trade 20 22,
   trade 24 26, trade 0 2, trade 3 4, trade 1 7, trade 14 15, trade 16 18, trade 17 23,
   trade 19 20, trade 22 25, trade 21 22, trade 21 24, trade 0 26, trade 2 4, trade 3 7,
   trade 1 5, trade 1 10, trade 6 10, trade 9 10, trade 8 9, trade 9 11, trade 11 12,
   trade 11 13, trade 13 15, trade 14 18, trade 16 23, trade 17 19, trade 20 22, trade 21 25,
   trade 24 26, trade 0 2, trade 3 4, trade 1 7, trade 5 10, trade 6 9, trade 8 11,
   trade 14 15, trade 16 18, trade 17 23, trade 19 20, trade 22 25, trade 21 24, trade 0 26,
   trade 2 4, trade 3 7, trade 1 5, trade 6 10, trade 8 9, trade 12 13, trade 13 15,
   trade 11 12, trade 14 18, trade 16 23, trade 17 19, trade 20 22, trade 21 25, trade 24 26,
   trade 0 2, trade 3 4, trade 1 7, trade 5 10, trade 6 9, trade 8 11, trade 12 13,
   trade 14 15, trade 16 18, trade 17 23, trade 19 20, trade 22 25, trade 21 24, trade 0 26,
   trade 2 4, trade 3 7, trade 1 5, trade 6 10, trade 8 9, trade 11 12, trade 13 15,
   trade 14 18, trade 16 23, trade 17 19, trade 20 22, trade 21 25, trade 24 26, trade 0 2,
   trade 3 4, trade 1 7, trade 5 10, trade 6 9, trade 8 11, trade 12 13, trade 14 15,
   trade 16 18, trade 17 23, trade 19 20, trade 22 25, trade 21 24, trade 0 26, trade 2 4,
   trade 3 7, trade 1 5, trade 6 10, trade 8 9, trade 11 12, trade 13 15, trade 14 18,
   trade 16 23, trade 17 19, trade 20 22, trade 21 25, trade 24 26, trade 0 2, trade 3 4,
   trade 1 7, trade 5 10, trade 6 9, trade 8 11, trade 12 13, trade 14 15, trade 16 18,
   trade 17 23, trade 19 20, trade 22 25, trade 21 24, trade 0 26, trade 2 4, trade 3 7,
   trade 1 5, trade 6 10, trade 8 9, trade 11 12, trade 13 15, trade 14 18, trade 16 23,
   trade 17 19, trade 20 22, trade 21 25, trade 24 26, trade 0 2, trade 3 4, trade 1 7,
   trade 5 10, trade 6 9, trade 8 11, trade 12 13, trade 14 15, trade 16 18, trade 17 23,
   trade 19 20, trade 22 25, trade 21 24, trade 0 26, trade 2 4, trade 3 7, trade 1 5,
   trade 6 10, trade 8 9, trade 11 12, trade 13 15, trade 14 18, trade 16 23, trade 17 19,
   trade 20 22, trade 21 25, trade 24 26, trade 0 2, trade 3 4, trade 1 7, trade 5 10,
   trade 6 9, trade 8 11, trade 12 13, trade 14 15, trade 16 18, trade 17 23, trade 19 20,
   trade 22 25, trade 21 24, trade 0 26, trade 2 4, trade 3 7, trade 1 5, trade 6 10,
   trade 8 9, trade 11 12, trade 13 15, trade 14 18, trade 16 23, trade 17 19, trade 20 22,
   trade 21 25, trade 24 26, trade 0 2, trade 3 4, trade 1 7, trade 5 10, trade 6 9,
   trade 8 11, trade 12 13, trade 14 15, trade 16 18, trade 17 23, trade 19 20, trade 22 25,
   trade 21 24, trade 0 26, trade 2 4, trade 3 7, trade 1 5, trade 6 10, trade 11 12,
   trade 13 15, trade 14 18, trade 16 23, trade 17 19, trade 20 22, trade 21 25, trade 24 26,
   trade 0 2, trade 3 4, trade 1 7, trade 5 10, trade 6 8, trade 8 9, trade 8 11,
   trade 12 13, trade 14 15, trade 16 18, trade 17 23, trade 19 20, trade 22 25, trade 21 24,
   trade 0 26, trade 2 4, trade 3 7, trade 1 5, trade 11 12, trade 13 15, trade 14 18,
   trade 16 23, trade 17 19, trade 20 22, trade 21 25, trade 24 26, trade 0 2, trade 3 4,
   trade 1 7, trade 9 11, trade 8 9, trade 6 9, trade 9 10, trade 5 10, trade 12 13,
   trade 14 15, trade 16 18, trade 17 23, trade 19 20, trade 22 25, trade 21 24, trade 0 26,
   trade 2 4, trade 3 7, trade 1 5, trade 6 10, trade 11 12, trade 13 15, trade 16 23,
   trade 17 19, trade 20 22, trade 21 25, trade 24 26, trade 0 2, trade 3 4, trade 1 7,
   trade 5 10, trade 12 13, trade 14 18, trade 16 18, trade 14 15, trade 17 23, trade 19 20,
   trade 22 25, trade 21 24, trade 2 4, trade 4 7, trade 3 7, trade 1 5, trade 6 9,
   trade 6 11, trade 6 8, trade 8 9, trade 6 10, trade 8 11, trade 8 12, trade 14 18,
   trade 18 23, trade 16 23, trade 17 19, trade 19 22, trade 20 22, trade 0 24, trade 0 26,
   trade 12 15, trade 13 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem order_twenty_seven_upper :
    ∃ trades : List (Trade 27), trades.length = 352 ∧ Covers trades := by
  refine ⟨schedule27, by decide, ?_⟩
  unfold Covers
  decide +kernel

/-- The least covering length exists and lies between 351 and 352, inclusive. -/
theorem order_twenty_seven_interval :
    ∃ trades : List (Trade 27), Covers trades ∧ 351 ≤ trades.length ∧
      trades.length ≤ 352 ∧
      ∀ other : List (Trade 27), Covers other → trades.length ≤ other.length := by
  classical
  let feasible (length : ℕ) := ∃ trades : List (Trade 27), Covers trades ∧ trades.length = length
  obtain ⟨witness, hlen, hc⟩ := order_twenty_seven_upper
  have existsLength : ∃ k, feasible k := ⟨352, witness, hc, hlen⟩
  obtain ⟨trades, hcovers, hmin⟩ := Nat.find_spec existsLength
  refine ⟨trades, hcovers, ?_, ?_, ?_⟩
  · exact (show 351 = (27 : ℕ).choose 2 by decide) ▸ known_lower_bound trades hcovers
  · rw [hmin]
    exact Nat.find_min' existsLength ⟨witness, hc, hlen⟩
  · intro other ho
    rw [hmin]
    exact Nat.find_min' existsLength ⟨other, ho, rfl⟩

end OMA.S_mo_510979

#print axioms OMA.S_mo_510979.order_twenty_seven_upper
#print axioms OMA.S_mo_510979.order_twenty_seven_interval
