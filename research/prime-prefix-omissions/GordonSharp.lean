import OMAStatements.S_oeis_a395056

/-!
STATUS: PARTIAL

# Exact three-omission minima for Gordon's prime prefixes

Source: https://oeis.org/A395056. In the list 1,2,3,5,7,… every integer has
a representation, by Bertrand's postulate and interval induction. A sufficiently
large gap gives an entire interval of even displacements where every prefix
requires at least three omissions. Some of those minima equal three by the
explicit witness 1, r, and the smaller endpoint of the gap. Factorial prime
gaps yield exact attainment arbitrarily far along the sequence.
-/

namespace Gordon
open OMA.S_oeis_a395056 Finset

noncomputable def prefixSum (k : ℕ) := ∑ i ∈ range k, h i

theorem prefix_succ (k : ℕ) : prefixSum (k+1) = prefixSum k + h k := sum_range_succ _ _

theorem h_strict : StrictMono h := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => simp [h]
  | succ i => exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)

theorem h_pos (i : ℕ) : 0 < h i :=
  lt_of_lt_of_le (show 0<h 0 by decide) (h_strict.monotone (Nat.zero_le i))

theorem prefix_strict : StrictMono prefixSum := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [prefix_succ]
  exact Nat.lt_add_of_pos_right (h_pos k)

theorem first_prefix {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, prefixSum j < n ∧ n ≤ prefixSum (j+1) := by
  classical
  have bound : ∃ k, n ≤ prefixSum k := ⟨n, prefix_strict.id_le n⟩
  cases e : Nat.find bound with
  | zero =>
    have h := Nat.find_spec bound
    rw [e] at h
    simp [prefixSum] at h
    omega
  | succ j =>
    refine ⟨j,?_,e ▸ Nat.find_spec bound⟩
    exact lt_of_not_ge (Nat.find_min bound (show j<Nat.find bound by omega))

theorem deficit_lt {j n : ℕ} (lo : prefixSum j < n) : prefixSum (j+1)-n < h j := by
  rw [prefix_succ]
  have := h_pos j
  omega

private noncomputable def idx (v : ℕ) : ℕ := if v=1 then 0 else Nat.count Nat.Prime v + 1

private theorem idx_left {v : ℕ} (hv : v=1 ∨ v.Prime) : h (idx v) = v := by
  rcases hv with rfl | pv
  · simp [idx,h]
  · simp [idx,pv.ne_one,h,Nat.nth_count pv]

theorem indices_of_values {j : ℕ} (D : Finset ℕ)
    (hv : ∀ v ∈ D, (v=1 ∨ v.Prime) ∧ v ≤ h j) :
    ∃ U ⊆ range (j+1), U.card ≤ D.card ∧ ∑ i ∈ U, h i = ∑ v ∈ D, v := by
  refine ⟨D.image idx,?_,card_image_le,?_⟩
  · intro i hi
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hi
    have := (h_strict.le_iff_le).mp ((idx_left (hv v hv').1).trans_le (hv v hv').2)
    exact mem_range.mpr (by omega)
  · rw [sum_image]
    · exact sum_congr rfl (fun v hm => idx_left (hv v hm).1)
    · intro x hx y hy he
      calc x = h (idx x) := (idx_left (hv x hx).1).symm
           _ = h (idx y) := congrArg h he
           _ = y := idx_left (hv y hy).1

def representable (n : ℕ) : Prop :=
  ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S, h i = n

theorem omit_deficit {n j : ℕ} (hn : n ≤ prefixSum (j+1)) {D : Finset ℕ}
    (hc : D.card ≤ 3) (hv : ∀ v ∈ D, (v=1 ∨ v.Prime) ∧ v ≤ h j)
    (hs : ∑ v ∈ D, v = prefixSum (j+1)-n) : representable n := by
  obtain ⟨U,hsub,hcard,hu⟩ := indices_of_values D hv
  refine ⟨j+1,U,hsub,hcard.trans hc,?_⟩
  have hi := sum_sdiff (f:=h) hsub
  change _ + _ = prefixSum (j+1) at hi
  omega

end Gordon

namespace Gordon
open Finset OMA.S_oeis_a395056

private theorem short_shape {S : Finset ℕ} (hs : S.card ≤ 2) :
    S = ∅ ∨ (∃ i, S = {i}) ∨ ∃ i l, i < l ∧ S = {i,l} := by
  by_cases z : S.card=0
  · exact Or.inl (card_eq_zero.mp z)
  by_cases o : S.card=1
  · exact Or.inr (Or.inl (card_eq_one.mp o))
  obtain ⟨i,l,ine,he⟩ := card_eq_two.mp (show S.card=2 by omega)
  rcases lt_or_gt_of_ne ine with h | h
  · exact Or.inr (Or.inr ⟨i,l,h,he⟩)
  · exact Or.inr (Or.inr ⟨l,i,h,by simpa [pair_comm] using he⟩)

private theorem two_sum_bound {k : ℕ} {S : Finset ℕ} (hs : S.card ≤ 2)
    (sub : S ⊆ range (k+2)) : ∑ i ∈ S, h i ≤ h k + h (k+1) := by
  rcases short_shape hs with rfl | ⟨i,rfl⟩ | ⟨i,l,il,rfl⟩
  · simp
  · have ii : i < k+2 := mem_range.mp (sub (by simp))
    simpa using (h_strict.monotone (show i ≤ k+1 by omega)).trans (Nat.le_add_left _ _)
  · have ll : l < k+2 := mem_range.mp (sub (by simp))
    simpa [il.ne] using Nat.add_le_add (h_strict.monotone (show i ≤ k by omega))
      (h_strict.monotone (show l ≤ k+1 by omega))

private theorem source_parity (i : ℕ) : h i = 2 ∨ Odd (h i) := by
  cases i with
  | zero => right; exact ⟨0,rfl⟩
  | succ i =>
    by_cases he : h (i+1) = 2
    · exact Or.inl he
    · have prime : (h (i+1)).Prime := Nat.prime_nth_prime i
      exact Or.inr (prime.odd_of_ne_two he)

private theorem gap_missing {j i t : ℕ} (left : h j < h (j+1)-t) (right : 0 < t) :
    h i + t ≠ h (j+1) := by
  by_cases ij : i ≤ j
  · have := h_strict.monotone ij; omega
  · have := h_strict.monotone (show j+1 ≤ i by omega); omega

private theorem first_two_impossible {j t : ℕ} (hu : 5 ≤ h j) (ht : 0 < t)
    (te : Even t) (gap : h j+t+4 ≤ h (j+1)) {S : Finset ℕ} (hs : S.card ≤ 2) :
    (∑ i ∈ S, h i) + t ≠ h (j+1) := by
  have prime : (h (j+1)).Prime := Nat.prime_nth_prime j
  have hp : Odd (h (j+1)) := prime.odd_of_ne_two (by omega)
  rcases short_shape hs with rfl | ⟨i,rfl⟩ | ⟨i,l,il,rfl⟩
  · simp; omega
  · simpa using gap_missing (j:=j) (i:=i) (t:=t) (by omega) ht
  · simp only [sum_insert (show i ∉ ({l} : Finset ℕ) by simp [il.ne]),sum_singleton]
    rcases source_parity i with e | io
    · have := gap_missing (j:=j) (i:=l) (t:=t+2) (by omega) (by omega)
      omega
    rcases source_parity l with e | lo
    · have := gap_missing (j:=j) (i:=i) (t:=t+2) (by omega) (by omega)
      omega
    obtain ⟨x,hx⟩ := io
    obtain ⟨y,hy⟩ := lo
    obtain ⟨w,hw⟩ := te
    obtain ⟨z,hz⟩ := hp
    omega

/-- For the consecutive last entries `h j` and `h (j+1)`, every even displacement
from 2 through their gap minus 4 forces three omissions across all prefixes. -/
theorem gap_forces_three {j t : ℕ} (hu : 5 ≤ h j) (ht : 0 < t) (te : Even t)
    (gap : h j+t+4 ≤ h (j+1)) {k : ℕ} {S : Finset ℕ} (sub : S ⊆ range k)
    (sum : ∑ i ∈ range k \ S, h i = prefixSum (j+1)+t) : 3 ≤ S.card := by
  by_contra! low
  have hs : S.card ≤ 2 := by omega
  have eq := sum_sdiff (f:=h) sub
  rw [sum] at eq
  change _ + _ = prefixSum k at eq
  have sp : prefixSum (j+2) = prefixSum (j+1) + h (j+1) := prefix_succ _
  have sq : prefixSum (j+3) = prefixSum (j+2) + h (j+2) := prefix_succ _
  have kp : j+2 ≤ k := by
    by_contra! hl
    have := prefix_strict.monotone (show k ≤ j+1 by omega)
    omega
  by_cases a : k = j+2
  · subst k
    have := first_two_impossible hu ht te gap hs
    omega
  by_cases b : k = j+3
  · subst k
    by_cases endmem : j+2 ∈ S
    · have era := sum_erase_add (f:=h) S endmem
      have ec := card_erase_add_one endmem
      have old := first_two_impossible hu ht te gap (S:=S.erase (j+2)) (by omega)
      omega
    · have ss : S ⊆ range (j+2) := by
        intro i im
        have hi := mem_range.mp (sub im)
        apply mem_range.mpr
        by_contra! bad
        have he : i = j+2 := by omega
        exact endmem (he ▸ im)
      have bound := two_sum_bound hs ss
      have := h_strict (show j+1 < j+2 by omega)
      omega
  obtain ⟨k,rfl⟩ : ∃ k', k=k'+2 := ⟨k-2,by omega⟩
  have sb := two_sum_bound hs sub
  have sk := prefix_succ k
  have sk' : prefixSum (k+2) = prefixSum (k+1) + h (k+1) := prefix_succ _
  have := prefix_strict.monotone (show j+2 ≤ k by omega)
  omega

end Gordon

namespace Gordon
open Finset OMA.S_oeis_a395056

theorem arbitrarily_large_gaps (N d : ℕ) :
    ∃ j, N ≤ j ∧ h j + d ≤ h (j+1) := by
  classical
  let K := h N + d + 3
  let M := K.factorial
  have KM : K ≤ M := Nat.self_le_factorial K
  have index_bound : M+2 ≤ h (M+2) := h_strict.id_le _
  have e : ∃ i, M+1 < h i := ⟨M+2,by omega⟩
  cases eq : Nat.find e with
  | zero =>
    have := Nat.find_spec e
    rw [eq] at this
    change M+1 < 1 at this
    omega
  | succ j =>
    have first := Nat.find_spec e
    rw [eq] at first
    have prev := Nat.find_min e (show j < Nat.find e by omega)
    have hN : h N ≤ M := (show h N ≤ K by dsimp [K]; omega).trans KM
    have jN : N < j+1 := h_strict.lt_iff_lt.mp (by omega)
    refine ⟨j,by omega,?_⟩
    by_contra! small
    let v := h (j+1)-M
    have vv : 2 ≤ v := by dsimp [v]; omega
    have upper : v ≤ K := by dsimp [v,K] at *; omega
    have eqv : h (j+1) = M+v := by dsimp [v]; omega
    have prime : (h (j+1)).Prime := Nat.prime_nth_prime j
    have dv : v ∣ h (j+1) := eqv ▸ dvd_add (Nat.dvd_factorial (by omega : 0<v) upper) dvd_rfl
    have pv := (Nat.dvd_prime prime).mp dv
    have := Nat.factorial_pos K
    change 0 < M at this
    omega

/-- Beyond every threshold there is a length-L arithmetic progression of step
two on which every representation in every prefix omits at least three entries. -/
theorem arbitrarily_long_obstructions (N L : ℕ) :
    ∃ n ≥ N, ∀ i < L, ∀ k : ℕ, ∀ S ⊆ range k,
      (∑ a ∈ range k \ S, h a) = n+2*i → 3 ≤ S.card := by
  obtain ⟨j,hj,hg⟩ := arbitrarily_large_gaps (N+5) (2*L+4)
  have sum_bound : j+1 ≤ prefixSum (j+1) := prefix_strict.id_le _
  have hjj : j ≤ h j := h_strict.id_le _
  refine ⟨prefixSum (j+1)+2,by omega,?_⟩
  intro i hi k S sub sum
  apply gap_forces_three (j:=j) (t:=2*(i+1)) (by omega)
    (by omega) ⟨i+1,by omega⟩ (by omega) sub
  omega

end Gordon

namespace Gordon
open Finset OMA.S_oeis_a395056

private theorem next_le_double (j : ℕ) : h (j+1) ≤ 2*h j := by
  obtain ⟨p,prime,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (h j) (h_pos j).ne'
  let i := Nat.count Nat.Prime p + 1
  have idp : h i = p := Nat.nth_count prime
  have ji : j < i := h_strict.lt_iff_lt.mp (idp ▸ lt)
  exact (h_strict.monotone (Nat.succ_le_of_lt ji)).trans (idp.trans_le le)

private theorem double_le_prefix (j : ℕ) : 2*h j ≤ prefixSum (j+1)+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have step := prefix_succ (j+1)
    have := next_le_double j
    omega

theorem all_subset_sums (k n : ℕ) (hn : n ≤ prefixSum k) :
    ∃ T ⊆ range k, ∑ i ∈ T, h i = n := by
  induction k generalizing n with
  | zero =>
    have hzero : prefixSum 0=0 := rfl
    obtain rfl : n=0 := by omega
    exact ⟨∅,empty_subset _,by simp⟩
  | succ k ih =>
    by_cases in_first : n ≤ prefixSum k
    · obtain ⟨T,sub,st⟩ := ih n in_first
      exact ⟨T,sub.trans (range_mono (by omega)),st⟩
    · have bound : h k ≤ prefixSum k+1 := by
        cases k with
        | zero => decide
        | succ j => exact (next_le_double j).trans (double_le_prefix j)
      have step := prefix_succ k
      obtain ⟨T,sub,st⟩ := ih (n-h k) (by omega)
      have out : k ∉ T := fun h => (Nat.lt_irrefl k) (mem_range.mp (sub h))
      refine ⟨insert k T,insert_subset (mem_range.mpr (by omega))
        (sub.trans (range_mono (by omega))),?_⟩
      rw [sum_insert out,st]
      omega

theorem represented (n : ℕ) : ∃ k : ℕ, ∃ S ⊆ range k, ∑ i ∈ range k \ S, h i = n := by
  obtain ⟨T,sub,st⟩ := all_subset_sums n n (prefix_strict.id_le n)
  refine ⟨n,range n \ T,sdiff_subset,?_⟩
  rw [Finset.sdiff_sdiff_eq_self sub]
  exact st

end Gordon

namespace Gordon
open Finset OMA.S_oeis_a395056

private theorem feasible_card (n : ℕ) :
    ∃ c : ℕ, ∃ k : ℕ, ∃ S ⊆ range k, (∑ i ∈ range k \ S, h i) = n ∧ S.card = c := by
  obtain ⟨k,S,sub,st⟩ := represented n
  exact ⟨S.card,k,S,sub,st,rfl⟩

/-- The least possible number of omitted terms among all prefixes. -/
noncomputable def omissionMinimum (n : ℕ) : ℕ := by
  classical
  exact Nat.find (feasible_card n)

theorem omissionMinimum_le_iff {n c : ℕ} : omissionMinimum n ≤ c ↔
    ∃ k : ℕ, ∃ S ⊆ range k, (∑ i ∈ range k \ S, h i) = n ∧ S.card ≤ c := by
  classical
  constructor
  · intro le
    obtain ⟨k,S,sub,st,sc⟩ := Nat.find_spec (feasible_card n)
    exact ⟨k,S,sub,st,sc.trans_le le⟩
  · rintro ⟨k,S,sub,st,sc⟩
    exact (Nat.find_min' (feasible_card n) (show ∃ l : ℕ, ∃ T ⊆ range l,
      (∑ i ∈ range l \ T, h i) = n ∧ T.card = S.card from ⟨k,S,sub,st,rfl⟩)).trans sc

/-- Arbitrarily far out, arbitrarily long step-two progressions consist of
inputs whose actual minimum number of omissions is at least three. -/
theorem long_runs_minimum_three (N L : ℕ) :
    ∃ n ≥ N, ∀ i < L, 3 ≤ omissionMinimum (n+2*i) := by
  obtain ⟨n,hn,all⟩ := arbitrarily_long_obstructions N L
  refine ⟨n,hn,?_⟩
  intro i hi
  by_contra! small
  obtain ⟨k,S,sub,st,sc⟩ := omissionMinimum_le_iff.mp (show omissionMinimum (n+2*i) ≤ 2 by omega)
  have := all i hi k S sub st
  omega

end Gordon

namespace Gordon
open Finset OMA.S_oeis_a395056

theorem exact_three_of_gap {j r : ℕ} (hu : 5 ≤ h j) (prime : r.Prime)
    (hr : 3 ≤ r) (ru : r < h j) (gap : h j+r+3 ≤ h (j+1)) :
    omissionMinimum (prefixSum (j+1) + (h (j+1) - (h j+r+1))) = 3 := by
  let t := h (j+1) - (h j+r+1)
  change omissionMinimum (prefixSum (j+1)+t) = 3
  have pu : (h j).Prime := by
    cases j with
    | zero => change 5 ≤ 1 at hu; omega
    | succ j => exact Nat.prime_nth_prime j
  have pp : (h (j+1)).Prime := Nat.prime_nth_prime j
  obtain ⟨x,hx⟩ := pu.odd_of_ne_two (by omega)
  obtain ⟨y,hy⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨z,hz⟩ := prime.odd_of_ne_two (by omega)
  have ht : 0 < t := by dsimp [t]; omega
  have te : Even t := by refine ⟨y-(x+z+1),?_⟩; dsimp [t]; omega
  have tg : h j+t+4 ≤ h (j+1) := by dsimp [t]; omega
  have st : prefixSum ((j+1)+1) = prefixSum (j+1) + h (j+1) := prefix_succ _
  apply le_antisymm
  · apply omissionMinimum_le_iff.mpr
    have rep := omit_deficit (j:=j+1) (n:=prefixSum (j+1)+t) (by dsimp [t]; omega)
      (D:={1,r,h j}) (by exact (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two)))
    have rv : ∀ v ∈ ({1,r,h j} : Finset ℕ), (v=1 ∨ v.Prime) ∧ v ≤ h (j+1) := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨Or.inl rfl,by omega⟩
      · exact ⟨Or.inr prime,by omega⟩
      · exact ⟨Or.inr pu,by omega⟩
    obtain ⟨k,S,sub,sc,sv⟩ := rep rv (by
      simp [ru.ne,show 1 ≠ h j by omega,show 1≠r by omega]
      dsimp [t]; omega)
    exact ⟨k,S,sub,sv,sc⟩
  · by_contra! below
    obtain ⟨k,S,sub,sv,sc⟩ := omissionMinimum_le_iff.mp (show omissionMinimum (prefixSum (j+1)+t) ≤ 2 by omega)
    have := gap_forces_three hu ht te tg sub sv
    omega

/-- Exact attainment of three occurs beyond every threshold. -/
theorem arbitrarily_large_exact_three (N : ℕ) : ∃ n ≥ N, omissionMinimum n = 3 := by
  obtain ⟨j,jN,gap⟩ := arbitrarily_large_gaps (N+5) 6
  have hh : j ≤ h j := h_strict.id_le _
  have ss : j+1 ≤ prefixSum (j+1) := prefix_strict.id_le _
  refine ⟨_,?_,exact_three_of_gap (j:=j) (r:=3) (by omega) (by decide) (by decide) (by omega) (by omega)⟩
  omega

end Gordon
