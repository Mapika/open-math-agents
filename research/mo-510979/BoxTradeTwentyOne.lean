import OMAStatements.S_mo_510979

/-!
# A covering schedule at order 21

The trades are in chronological order and use box labels 0 through 20.
This is the order-21 instance of the construction in
trading_box_prime_family.py, checked against the definitions for MO 510979.
-/

namespace OMA.S_mo_510979

private def trade (a b : Fin 21) (h : a ≠ b := by decide) : Trade 21 := ⟨a, b, h⟩

private def schedule21 : List (Trade 21) :=
  [trade 16 17, trade 12 18, trade 11 12, trade 11 19, trade 17 19, trade 18 19, trade 14 15,
   trade 14 16, trade 13 14, trade 13 15, trade 12 13, trade 10 13, trade 10 19, trade 10 11,
   trade 11 13, trade 11 12, trade 12 14, trade 12 15, trade 10 18, trade 10 11, trade 16 17,
   trade 17 18, trade 15 16, trade 18 19, trade 16 17, trade 14 15, trade 19 10, trade 17 18,
   trade 15 16, trade 13 14, trade 11 12, trade 3 2, trade 4 3, trade 5 4, trade 6 5,
   trade 7 6, trade 8 7, trade 9 8, trade 0 9, trade 1 0, trade 20 0, trade 20 9,
   trade 20 8, trade 20 7, trade 20 6, trade 20 5, trade 20 4, trade 20 3, trade 20 2,
   trade 20 1, trade 9 17, trade 8 10, trade 7 16, trade 6 18, trade 5 19, trade 4 14,
   trade 3 11, trade 2 12, trade 1 15, trade 0 13, trade 7 0, trade 8 6, trade 9 5,
   trade 2 4, trade 3 1, trade 6 7, trade 5 8, trade 4 9, trade 1 2, trade 0 3,
   trade 7 0, trade 8 6, trade 9 5, trade 2 4, trade 3 1, trade 6 7, trade 5 8,
   trade 4 9, trade 1 2, trade 0 3, trade 7 0, trade 8 6, trade 9 5, trade 2 4,
   trade 3 1, trade 6 7, trade 5 8, trade 4 9, trade 1 2, trade 0 3, trade 7 0,
   trade 8 6, trade 9 5, trade 2 4, trade 3 1, trade 6 7, trade 5 8, trade 4 9,
   trade 1 2, trade 0 3, trade 7 0, trade 8 6, trade 9 5, trade 2 4, trade 3 1,
   trade 13 11, trade 12 14, trade 19 15, trade 18 16, trade 17 10, trade 10 13, trade 11 12,
   trade 14 19, trade 15 18, trade 16 17, trade 13 11, trade 12 14, trade 19 15, trade 18 16,
   trade 17 10, trade 10 13, trade 11 12, trade 14 19, trade 15 18, trade 16 17, trade 13 11,
   trade 12 14, trade 19 15, trade 18 16, trade 17 10, trade 10 13, trade 11 12, trade 14 19,
   trade 15 18, trade 16 17, trade 13 11, trade 12 14, trade 19 15, trade 18 16, trade 17 10,
   trade 10 13, trade 11 12, trade 14 19, trade 15 18, trade 16 17, trade 13 11, trade 12 14,
   trade 19 15, trade 18 16, trade 17 10, trade 10 3, trade 11 5, trade 12 2, trade 13 1,
   trade 14 4, trade 15 9, trade 16 8, trade 17 6, trade 18 0, trade 19 7, trade 20 11,
   trade 20 12, trade 20 13, trade 20 14, trade 20 15, trade 20 16, trade 20 17, trade 20 18,
   trade 20 19, trade 20 10, trade 11 10, trade 10 19, trade 19 18, trade 18 17, trade 17 16,
   trade 16 15, trade 15 14, trade 14 13, trade 13 12, trade 1 2, trade 3 4, trade 5 6,
   trade 7 8, trade 9 0, trade 4 5, trade 6 7, trade 8 9, trade 5 6, trade 7 8,
   trade 6 7, trade 0 1, trade 0 8, trade 2 5, trade 2 4, trade 1 2, trade 1 3,
   trade 0 1, trade 0 9, trade 0 3, trade 2 3, trade 3 5, trade 3 4, trade 4 6,
   trade 4 5, trade 8 9, trade 7 9, trade 1 9, trade 1 2, trade 2 8, trade 6 7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem order_twenty_one :
    ∃ trades : List (Trade 21), trades.length = (21 : ℕ).choose 2 ∧ Covers trades := by
  refine ⟨schedule21, by decide, ?_⟩
  unfold Covers
  decide +kernel

end OMA.S_mo_510979

#print axioms OMA.S_mo_510979.order_twenty_one
