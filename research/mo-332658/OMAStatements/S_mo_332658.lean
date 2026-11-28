import Mathlib

/-!
# Minimum transitive dominating subtournament

Source: https://mathoverflow.net/questions/332658
Credit: @Mapika

The question asks whether every positive k is attained as the minimum size of a
dominating set whose induced tournament is transitive. A vertex outside the
chosen set must receive an edge from a chosen vertex.
-/

namespace OMA.S_mo_332658

def IsTournament {V : Type} (r : V → V → Prop) : Prop :=
  (∀ v, ¬ r v v) ∧ ∀ u v, u ≠ v → (r u v ↔ ¬ r v u)

def Good {V : Type} (r : V → V → Prop) (S : Finset V) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c) ∧
  (∀ v, v ∉ S → ∃ a ∈ S, r a v)

def ExactSize {V : Type} (r : V → V → Prop) (k : ℕ) : Prop :=
  (∃ S : Finset V, Good r S ∧ S.card = k) ∧ ∀ S : Finset V, Good r S → k ≤ S.card

theorem main : ∀ k : ℕ, 0 < k →
    ∃ V : Type, Finite V ∧ ∃ r : V → V → Prop, IsTournament r ∧ ExactSize r k := by
  sorry

end OMA.S_mo_332658
