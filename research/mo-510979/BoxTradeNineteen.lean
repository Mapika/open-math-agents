import BoxTradeLowerBound

/-!
# An optimal covering schedule at order 19

The boxes initially contain their corresponding tokens. The chronological
schedule below covers all 361 incidences in 171 trades. The general
incidence lower bound shows that no shorter covering schedule exists.
Source: https://mathoverflow.net/questions/510979
-/

namespace OMA.S_mo_510979

private def trade (a b : Fin 19) (h : a ≠ b := by decide) : Trade 19 := ⟨a, b, h⟩

private def schedule19 : List (Trade 19) :=
  [trade 6 7, trade 7 9, trade 9 15, trade 15 18, trade 2 18, trade 2 5, trade 1 5,
   trade 1 17, trade 12 17, trade 8 12, trade 8 10, trade 3 10, trade 3 16, trade 13 16,
   trade 8 14, trade 8 15, trade 0 13, trade 0 11, trade 9 14, trade 6 14, trade 12 14,
   trade 13 14, trade 5 14, trade 4 11, trade 11 14, trade 0 14, trade 10 14, trade 14 16,
   trade 1 14, trade 7 14, trade 2 14, trade 14 17, trade 5 8, trade 14 18, trade 3 14,
   trade 0 5, trade 0 14, trade 4 14, trade 4 17, trade 12 17, trade 11 12, trade 11 13,
   trade 2 11, trade 13 16, trade 7 16, trade 0 2, trade 2 8, trade 3 7, trade 1 3,
   trade 2 3, trade 1 6, trade 2 10, trade 2 17, trade 2 18, trade 2 5, trade 2 16,
   trade 2 13, trade 6 9, trade 2 15, trade 2 6, trade 1 2, trade 0 4, trade 4 7,
   trade 2 12, trade 7 10, trade 9 10, trade 2 10, trade 9 17, trade 16 17, trade 3 16,
   trade 3 5, trade 0 1, trade 1 8, trade 5 15, trade 15 18, trade 1 15, trade 15 17,
   trade 1 5, trade 1 9, trade 1 3, trade 1 15, trade 6 18, trade 1 18, trade 1 11,
   trade 1 4, trade 1 16, trade 7 11, trade 12 16, trade 1 6, trade 11 15, trade 6 15,
   trade 6 8, trade 8 9, trade 9 18, trade 17 18, trade 0 17, trade 12 17, trade 8 17,
   trade 12 18, trade 7 12, trade 0 5, trade 4 5, trade 12 13, trade 5 12, trade 12 17,
   trade 6 12, trade 9 12, trade 3 12, trade 12 15, trade 4 12, trade 4 7, trade 4 6,
   trade 7 18, trade 10 18, trade 16 18, trade 0 4, trade 0 11, trade 17 18, trade 15 18,
   trade 13 17, trade 5 18, trade 9 18, trade 5 13, trade 5 7, trade 0 9, trade 7 11,
   trade 7 18, trade 10 11, trade 8 10, trade 0 10, trade 3 8, trade 0 15, trade 0 16,
   trade 3 4, trade 0 17, trade 0 4, trade 4 10, trade 3 10, trade 8 10, trade 5 15,
   trade 3 16, trade 5 6, trade 9 16, trade 13 16, trade 7 16, trade 4 15, trade 5 9,
   trade 8 13, trade 7 8, trade 9 11, trade 13 16, trade 10 13, trade 6 13, trade 9 17,
   trade 9 13, trade 4 13, trade 10 11, trade 11 15, trade 3 13, trade 4 7, trade 6 7,
   trade 10 13, trade 6 8, trade 3 11, trade 3 8, trade 3 15, trade 4 6, trade 6 10,
   trade 6 8, trade 11 16, trade 9 11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem order_nineteen :
    ∃ trades : List (Trade 19), trades.length = (19 : ℕ).choose 2 ∧ Covers trades := by
  refine ⟨schedule19, by decide, ?_⟩
  unfold Covers
  decide +kernel

theorem order_nineteen_optimal :
    ∃ trades : List (Trade 19), trades.length = 171 ∧ Covers trades ∧
      ∀ other : List (Trade 19), Covers other → trades.length ≤ other.length := by
  obtain ⟨trades, hlen, hc⟩ := order_nineteen
  refine ⟨trades, hlen.trans (by decide), hc, ?_⟩
  intro other ho
  rw [hlen]
  exact known_lower_bound other ho

end OMA.S_mo_510979

#print axioms OMA.S_mo_510979.order_nineteen
#print axioms OMA.S_mo_510979.order_nineteen_optimal
