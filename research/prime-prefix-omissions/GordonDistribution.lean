import GordonSharp

/-!
# Frequency of a single omission and eventual three-omission transfer

For the source sequence OEIS A395056 we count the exact one-deletion minima
on each interval between successive prefix sums. A separate theorem derives the
eventual upper bound from an eventual balanced distinct ternary prime theorem.
The written argument supplies that analytic input from Matomäki–Maynard–Shao.
-/

open Finset OMA.S_oeis_a395056
namespace Gordon

/-- Some prefix represents the input after exactly one deletion, and no prefix has
the input as its full sum. -/
def oneMinimum (n : ℕ) : Prop :=
  (∃ k i : ℕ, i < k ∧ (∑ l ∈ (range k).erase i, h l) = n) ∧
    ∀ t, prefixSum t ≠ n

private theorem sum_one_erase {i k : ℕ} (hi : i < k) :
    (∑ l ∈ (range k).erase i, h l) + h i = prefixSum k := by
  exact sum_erase_add _ _ (mem_range.mpr hi)

theorem oneMinimum_block {j n : ℕ} (lo : prefixSum j < n) (hi : n ≤ prefixSum (j+1)) :
    oneMinimum n ↔ ∃ i < j, n + h i = prefixSum (j+1) := by
  constructor
  · rintro ⟨⟨k,i,hik,he⟩,hn⟩
    have eq := sum_one_erase hik
    rw [he] at eq
    have below : n < prefixSum (j+1) := lt_of_le_of_ne hi (Ne.symm (hn _))
    have ks : j+1 ≤ k := by
      by_contra! bad
      have := prefix_strict.monotone (show k ≤ j by omega)
      omega
    have kp : k ≤ j+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
      rw [prefix_succ] at eq
      have hm := h_strict.monotone (show i ≤ k by omega)
      by_contra! bad
      have := prefix_strict.monotone (show j+1 ≤ k by omega)
      omega
    have ke : k = j+1 := by omega
    subst k
    refine ⟨i,?_,eq⟩
    have : i ≠ j := by
      intro e
      rw [e,prefix_succ] at eq
      omega
    omega
  · rintro ⟨i,hij,eq⟩
    have ie : i < j+1 := by omega
    refine ⟨⟨j+1,i,ie,?_⟩,?_⟩
    · have := sum_one_erase ie
      omega
    · intro t et
      by_cases side : t ≤ j
      · have := prefix_strict.monotone side
        omega
      · have := prefix_strict.monotone (show j+1 ≤ t by omega)
        have := h_pos i
        omega

theorem oneMinimum_count (j : ℕ) :
    Nat.card {n : ℕ // prefixSum j < n ∧ n ≤ prefixSum (j+1) ∧ oneMinimum n} = j := by
  classical
  let f (i : Fin j) : {n : ℕ // prefixSum j < n ∧ n ≤ prefixSum (j+1) ∧ oneMinimum n} := by
    let n := prefixSum (j+1)-h i
    have hs := prefix_succ j
    have hl := h_strict i.isLt
    have lo : prefixSum j < n := by dsimp [n]; omega
    have hi : n ≤ prefixSum (j+1) := Nat.sub_le _ _
    exact ⟨n,lo,hi,(oneMinimum_block lo hi).2 ⟨i,i.isLt,by dsimp [n]; omega⟩⟩
  have inj : Function.Injective f := by
    intro i l he
    have hf := congrArg Subtype.val he
    change prefixSum (j+1)-h i = prefixSum (j+1)-h l at hf
    have := prefix_succ j
    have := h_strict i.isLt
    have := h_strict l.isLt
    exact Fin.ext (h_strict.injective (by omega))
  have surj : Function.Surjective f := by
    rintro ⟨n,lo,hi,hn⟩
    obtain ⟨i,ij,eq⟩ := (oneMinimum_block lo hi).1 hn
    refine ⟨⟨i,ij⟩,Subtype.ext ?_⟩
    change prefixSum (j+1)-h i = n
    omega
  simpa using (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

end Gordon

open OMA.S_oeis_a395056 Finset
namespace Gordon

/-- A usual asymptotic ternary theorem suffices for eventuality even if the
first deficit is a small odd integer. Two further primes cover that case. -/
theorem eventual_of_balanced_triples (D : ℕ)
    (balanced : ∀ m : ℕ, D ≤ m → Odd m →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        p+q+r=m ∧ 5*p≤2*m ∧ 5*q≤2*m ∧ 5*r≤2*m) :
    ∃ N, ∀ n, N ≤ n → representable n := by
  refine ⟨prefixSum (2*D+4)+1,?_⟩
  intro n hn
  obtain ⟨j,lo,hi⟩ := first_prefix (show 0<n by omega)
  have ji := prefix_strict.lt_iff_lt.mp (show prefixSum (2*D+4)<prefixSum (j+1) by omega)
  have hj : j ≤ h j := h_strict.id_le j
  let d := prefixSum (j+1)-n
  have hd : d < h j := deficit_lt lo
  let q := h (j+1)
  let r := h ((j+1)+1)
  have hpq : h j < q := h_strict (Nat.lt_succ_self j)
  have hqr : q < r := h_strict (Nat.lt_succ_self _)
  have qp : q.Prime := Nat.prime_nth_prime j
  have rp : r.Prime := Nat.prime_nth_prime (j+1)
  have qo : Odd q := qp.odd_of_ne_two (by omega)
  have ro : Odd r := rp.odd_of_ne_two (by omega)
  have a : prefixSum ((j+1)+1) = prefixSum (j+1)+q := prefix_succ _
  have b : prefixSum (((j+1)+1)+1) = prefixSum ((j+1)+1)+r := prefix_succ _
  have use_three (k m : ℕ) (lower : D ≤ m) (odd : Odd m)
      (cap : 2*m ≤ 5*h k) (sum : n+m = prefixSum (k+1)) : representable n := by
    obtain ⟨u,v,w,up,vp,wp,uv,uw,vw,eq,bu,bv,bw⟩ := balanced m lower odd
    apply omit_deficit (j:=k) (D:={u,v,w}) (by omega)
    · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨Or.inr up,by omega⟩
      · exact ⟨Or.inr vp,by omega⟩
      · exact ⟨Or.inr wp,by omega⟩
    · simp [uv,uw,vw]
      omega
  have dn : n+d=prefixSum (j+1) := by dsimp [d]; omega
  rcases Nat.even_or_odd d with he|ho
  · exact use_three (j+1) (d+q) (by omega) (he.add_odd qo) (by change 2*(d+q) ≤ 5*q; omega) (by omega)
  · by_cases large : D ≤ d
    · exact use_three j d large ho (by omega) dn
    · exact use_three ((j+1)+1) (d+q+r) (by omega) ((ho.add_odd qo).add_odd ro)
        (by change 2*(d+q+r) ≤ 5*r; omega) (by omega)

end Gordon

#print axioms Gordon.oneMinimum_count
#print axioms Gordon.eventual_of_balanced_triples
