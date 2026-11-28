import BoxTradeLowerBound

/-!
# An optimal covering schedule at order 23

The boxes initially contain their corresponding tokens. The chronological
schedule below covers all 529 incidences in 253 trades. The general
incidence lower bound shows that no shorter covering schedule exists.
Source: https://mathoverflow.net/questions/510979
-/

namespace OMA.S_mo_510979

private def trade (a b : Fin 23) (h : a ≠ b := by decide) : Trade 23 := ⟨a, b, h⟩

private def schedule23 : List (Trade 23) :=
  [trade 5 13, trade 0 15, trade 3 15, trade 13 15, trade 6 13, trade 6 18, trade 15 17,
   trade 8 15, trade 9 15, trade 2 15, trade 7 11, trade 11 15, trade 10 15, trade 4 15,
   trade 16 21, trade 15 16, trade 5 15, trade 5 22, trade 14 15, trade 1 15, trade 4 19,
   trade 4 8, trade 8 14, trade 3 14, trade 3 9, trade 9 20, trade 1 20, trade 1 11,
   trade 11 17, trade 11 21, trade 0 17, trade 0 18, trade 13 18, trade 12 13, trade 12 22,
   trade 10 22, trade 10 16, trade 6 16, trade 2 6, trade 2 7, trade 5 7, trade 7 20,
   trade 5 15, trade 4 6, trade 6 7, trade 6 11, trade 6 22, trade 6 13, trade 6 14,
   trade 6 19, trade 6 21, trade 3 6, trade 2 6, trade 6 10, trade 11 12, trade 9 11,
   trade 6 11, trade 1 6, trade 5 6, trade 6 17, trade 6 8, trade 9 14, trade 8 9,
   trade 0 17, trade 0 14, trade 0 7, trade 0 5, trade 1 7, trade 3 10, trade 1 3,
   trade 3 4, trade 2 4, trade 9 22, trade 5 9, trade 2 17, trade 2 16, trade 17 20,
   trade 18 20, trade 18 19, trade 9 18, trade 8 16, trade 8 9, trade 1 8, trade 12 17,
   trade 4 14, trade 2 4, trade 10 12, trade 2 7, trade 9 12, trade 4 9, trade 0 9,
   trade 9 10, trade 6 9, trade 9 20, trade 9 21, trade 9 11, trade 9 13, trade 7 20,
   trade 18 20, trade 16 18, trade 10 16, trade 10 22, trade 11 22, trade 1 10, trade 11 12,
   trade 8 12, trade 8 21, trade 8 17, trade 13 21, trade 13 19, trade 2 10, trade 10 13,
   trade 3 19, trade 8 10, trade 6 8, trade 5 10, trade 7 10, trade 10 17, trade 0 10,
   trade 10 20, trade 10 14, trade 10 19, trade 10 18, trade 13 19, trade 8 19, trade 11 19,
   trade 1 19, trade 1 21, trade 14 21, trade 14 20, trade 4 20, trade 4 5, trade 7 20,
   trade 7 16, trade 7 13, trade 0 7, trade 2 7, trade 13 18, trade 12 13, trade 12 22,
   trade 5 22, trade 7 22, trade 7 10, trade 1 7, trade 7 19, trade 7 14, trade 7 12,
   trade 12 17, trade 5 8, trade 8 17, trade 21 22, trade 17 21, trade 0 21, trade 0 11,
   trade 1 11, trade 1 16, trade 1 8, trade 14 16, trade 13 16, trade 14 20, trade 7 20,
   trade 9 16, trade 16 17, trade 5 16, trade 5 11, trade 0 16, trade 2 16, trade 16 22,
   trade 12 16, trade 16 21, trade 16 20, trade 2 4, trade 2 21, trade 18 21, trade 18 19,
   trade 19 22, trade 0 22, trade 12 19, trade 11 12, trade 0 9, trade 3 9, trade 3 13,
   trade 13 16, trade 3 5, trade 5 18, trade 5 20, trade 1 13, trade 1 5, trade 1 11,
   trade 1 4, trade 3 4, trade 13 19, trade 19 21, trade 21 22, trade 11 22, trade 4 21,
   trade 0 21, trade 18 21, trade 5 18, trade 5 17, trade 3 14, trade 5 14, trade 8 14,
   trade 8 20, trade 20 21, trade 12 20, trade 1 21, trade 2 18, trade 0 2, trade 14 19,
   trade 2 19, trade 1 18, trade 2 18, trade 15 21, trade 3 15, trade 15 19, trade 3 13,
   trade 1 3, trade 3 11, trade 15 17, trade 4 15, trade 3 15, trade 4 20, trade 14 20,
   trade 17 22, trade 20 22, trade 8 22, trade 14 22, trade 0 14, trade 0 2, trade 0 19,
   trade 0 18, trade 13 18, trade 4 13, trade 4 12, trade 8 12, trade 12 17, trade 4 11,
   trade 3 14, trade 3 17, trade 8 17, trade 2 17, trade 1 2, trade 2 11, trade 4 19,
   trade 3 4, trade 14 18, trade 12 18, trade 19 22, trade 12 17, trade 0 22, trade 3 12,
   trade 5 15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem order_twenty_three :
    ∃ trades : List (Trade 23), trades.length = (23 : ℕ).choose 2 ∧ Covers trades := by
  refine ⟨schedule23, by decide, ?_⟩
  unfold Covers
  decide +kernel

theorem order_twenty_three_optimal :
    ∃ trades : List (Trade 23), trades.length = 253 ∧ Covers trades ∧
      ∀ other : List (Trade 23), Covers other → trades.length ≤ other.length := by
  obtain ⟨trades, hlen, hc⟩ := order_twenty_three
  refine ⟨trades, hlen.trans (by decide), hc, ?_⟩
  intro other ho
  rw [hlen]
  exact known_lower_bound other ho

end OMA.S_mo_510979

#print axioms OMA.S_mo_510979.order_twenty_three
#print axioms OMA.S_mo_510979.order_twenty_three_optimal
