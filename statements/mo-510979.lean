import Mathlib

/-!
# Completing every Pokédex by trading

Source: https://mathoverflow.net/questions/510979
Credit: @Mapika

JetfiRex asks whether every odd number of boxes at least five admits a
covering schedule with exactly n.choose 2 trades.
A schedule may use the same pair of boxes repeatedly.
-/

namespace OMA.S_mo_510979

/-- A trade exchanges the contents of two distinct, fixed boxes. -/
structure Trade (n : ℕ) where
  first : Fin n
  second : Fin n
  distinct : first ≠ second

/-- Each pair records a box and the token that arrives there. -/
def arrivals {n : ℕ} (contents : Fin n → Fin n) :
    List (Trade n) → List (Fin n × Fin n)
  | [] => []
  | trade :: rest =>
    let next := contents ∘ Equiv.swap trade.first trade.second
    (trade.first, contents trade.second) :: (trade.second, contents trade.first) ::
      arrivals next rest

/-- Box i starts with token i. Other visits occur when a trade brings a token
into a box. -/
def Covers {n : ℕ} (trades : List (Trade n)) : Prop :=
  ∀ box token : Fin n, box = token ∨ (box, token) ∈ arrivals id trades

/-- The open odd-order conjecture, excluding the exceptional order three. -/
theorem main : ∀ n : ℕ, Odd n → 5 ≤ n →
    ∃ trades : List (Trade n), trades.length = n.choose 2 ∧ Covers trades := by
  sorry

end OMA.S_mo_510979
