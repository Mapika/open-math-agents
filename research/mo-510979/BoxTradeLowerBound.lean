import OMAStatements.S_mo_510979

/-!
# The incidence lower bound for trading

JetfiRex states this lower bound in MathOverflow question 510979.
Alexander H gives the counting proof in the Math Stack Exchange cross-post
https://math.stackexchange.com/questions/5134286.
-/

namespace OMA.S_mo_510979

private theorem length_arrivals {n : ℕ} (trades : List (Trade n)) (contents : Fin n → Fin n) :
    (arrivals contents trades).length = 2 * trades.length := by
  induction trades generalizing contents with
  | nil => rfl
  | cons t ts ih => simp [arrivals, ih, Nat.mul_succ]

/-- Every covering schedule requires at least n choose 2 trades. -/
theorem known_lower_bound {n : ℕ} (trades : List (Trade n)) (covered : Covers trades) :
    n.choose 2 ≤ trades.length := by
  let diagonal := Finset.univ.image fun i : Fin n => (i, i)
  let arrived := (arrivals id trades).toFinset
  have subset : (Finset.univ : Finset (Fin n × Fin n)) ⊆ diagonal ∪ arrived := by
    intro p _
    obtain ⟨box, token⟩ := p
    rcases covered box token with h | h
    · subst token
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨box, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
  have hcount : n * n ≤ n + 2 * trades.length := calc
    n * n = (Finset.univ : Finset (Fin n × Fin n)).card := by simp
    _ ≤ (diagonal ∪ arrived).card := Finset.card_le_card subset
    _ ≤ diagonal.card + arrived.card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin n)).card + (arrivals id trades).length :=
      Nat.add_le_add Finset.card_image_le (List.toFinset_card_le _)
    _ = n + 2 * trades.length := by simp [length_arrivals]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.choose_two_right, Nat.succ_sub_one]
    have h : (n+1) * n ≤ 2 * trades.length := by nlinarith
    omega

end OMA.S_mo_510979

#print axioms OMA.S_mo_510979.known_lower_bound
