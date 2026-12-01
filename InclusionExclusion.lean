import OMAStatements.S_oeis_a110128

/-!
STATUS: PARTIAL. The two lemmas prove the counting setup for the registered recurrence.

# Inclusion–exclusion for distance-two permutation counts

This formalizes the first counting step in the rectangular dinner-table
problem of Tauraso, against the registered sequence OMA.S_oeis_a110128.a.
The inclusion–exclusion theorem used below is due to Mathlib.
-/

namespace A110128.InclusionExclusion

open OMA.S_oeis_a110128

/-- Each position edge is listed once by increasing endpoint. -/
def positionEdges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.2.val = e.1.val + 2

/-- Permutations mapping every selected position edge to values at distance two. -/
noncomputable def realizing {n : ℕ} (T : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p => ∀ e ∈ T, Nat.dist (p e.1).val (p e.2).val = 2

/-- The registered count is the alternating sum over all selected position edges. -/
theorem count_eq_alternating_sum (n : ℕ) :
    (a n : ℤ) = ∑ T ∈ (positionEdges n).powerset, (-1 : ℤ) ^ T.card * (realizing T).card := by
  classical
  let bad (e : Fin n × Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun p => Nat.dist (p e.1).val (p e.2).val = 2
  have good : Finset.univ.filter (fun p : Equiv.Perm (Fin n) => Admissible p) =
      (positionEdges n).inf (fun e => (bad e)ᶜ) := by
    ext p
    rw [Finset.mem_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inf, Finset.mem_compl,
      positionEdges, Admissible, bad, Prod.forall]
  have selected (T : Finset (Fin n × Fin n)) : T.inf bad = realizing T := by
    ext p
    simp only [Finset.mem_inf, realizing, bad, Finset.mem_filter, Finset.mem_univ, true_and]
  simpa only [a, good, selected] using
    Finset.inclusion_exclusion_card_inf_compl (positionEdges n) bad

#print axioms count_eq_alternating_sum


/-- Consecutive increments of a path on the integer line cannot change sign
without immediately returning to the point two steps earlier. -/
private theorem straight_run (f : ℕ → ℤ) (k : ℕ)
    (step : ∀ j < k, f (j+1) - f j = 2 ∨ f (j+1) - f j = -2)
    (apart : ∀ j, j+2 ≤ k → f (j+2) ≠ f j) :
    (∀ j ≤ k, f j = f 0 + 2 * j) ∨ (∀ j ≤ k, f j = f 0 - 2 * j) := by
  by_cases hk : k = 0
  · subst k
    left
    intro j hj
    obtain rfl : j = 0 := by omega
    simp
  have constant : ∀ j < k, f (j+1) - f j = f 1 - f 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have h := ih (by omega)
      have old := step j (by omega)
      have next := step (j+1) hj
      have noReturn := apart j (by omega)
      change f (j+1+1) ≠ f j at noReturn
      rcases old with ho | ho <;> rcases next with hn | hn <;> omega
  have affine : ∀ j ≤ k, f j = f 0 + ↑j * (f 1 - f 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have hs := constant j (by omega)
      rw [Nat.cast_succ]
      linear_combination hs + prev
  rcases step 0 (by omega) with up | down
  · exact Or.inl (fun j hj => by rw [affine j hj, up]; ring)
  · exact Or.inr (fun j hj => by rw [affine j hj, down]; ring)

/-- On an embedded run of selected edges the values of any realizing
permutation form an increasing or decreasing arithmetic progression of step two. -/
theorem realizing_run_orientation {n k : ℕ} {T : Finset (Fin n × Fin n)}
    (path : Fin (k+1) ↪ Fin n) (edges : ∀ i : Fin k, (path i.castSucc, path i.succ) ∈ T)
    {p : Equiv.Perm (Fin n)} (hp : p ∈ realizing T) :
    (∀ i, (p (path i)).val = (p (path 0)).val + 2 * i.val) ∨
    (∀ i, (p (path 0)).val = (p (path i)).val + 2 * i.val) := by
  classical
  have hp' : ∀ e ∈ T, Nat.dist (p e.1).val (p e.2).val = 2 :=
    (Finset.mem_filter.mp hp).2
  let ix (j : ℕ) : Fin (k+1) := ⟨min j k, by omega⟩
  let f (j : ℕ) : ℤ := (p (path (ix j))).val
  have xi (i : Fin (k+1)) : ix i.val = i := by
    apply Fin.ext
    exact Nat.min_eq_left (by omega)
  have fval (i : Fin (k+1)) : f i.val = ((p (path i)).val : ℤ) := by
    dsimp only [f]
    rw [xi]
  have zero : f 0 = ((p (path 0)).val : ℤ) := fval 0
  have step (j : ℕ) (hj : j < k) : f (j+1) - f j = 2 ∨ f (j+1) - f j = -2 := by
    let i : Fin k := ⟨j,hj⟩
    have d := hp' _ (edges i)
    change Nat.dist (p (path i.castSucc)).val (p (path i.succ)).val = 2 at d
    change f i.succ.val - f i.castSucc.val = 2 ∨ f i.succ.val - f i.castSucc.val = -2
    rw [fval, fval]
    unfold Nat.dist at d
    omega
  have apart (j : ℕ) (hj : j+2 ≤ k) : f (j+2) ≠ f j := by
    intro h
    dsimp only [f] at h
    have eq : ix (j+2) = ix j := path.injective (p.injective (Fin.ext (by exact_mod_cast h)))
    have hh := congrArg Fin.val eq
    dsimp [ix] at hh
    omega
  rcases straight_run f k step apart with up | down
  · left
    intro i
    have h := up i.val (by omega)
    rw [fval,zero] at h
    exact_mod_cast h
  · right
    intro i
    have h := down i.val (by omega)
    rw [fval,zero] at h
    omega

#print axioms realizing_run_orientation
end A110128.InclusionExclusion
