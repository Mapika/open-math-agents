import CyclicArrangements

namespace BarkerExact
open OMA.S_oeis_a334625 BarkerCycles

private def paths : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (paths k).flatMap fun l =>
      ((List.range' 1 8).filter fun x => !(l.contains x) && trace (x::l)).map (·::l)

private lemma trace_tail {x : ℕ} {l : List ℕ} (ht : trace (x::l) = true) : trace l = true := by
  rcases l with _|⟨a,_|⟨b,s⟩⟩
  · rfl
  · rfl
  · exact (Bool.and_eq_true_iff.mp ht).2

private lemma mem_paths {l : List ℕ} (hd : l.Nodup)
    (hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 8) (ht : trace l = true) : l ∈ paths l.length := by
  induction l with
  | nil => simp [paths]
  | cons x l ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    have hbt (y) (hy : y ∈ l) := hb y (List.mem_cons_of_mem _ hy)
    have hx := hb x List.mem_cons_self
    have hm : x ∈ List.range' 1 8 := List.mem_range'.mpr ⟨x-1, by omega, by omega⟩
    exact List.mem_flatMap.mpr ⟨l, ih hd hbt (trace_tail ht), List.mem_map.mpr ⟨x,
      List.mem_filter.mpr ⟨hm, by simp [hn, ht]⟩, rfl⟩⟩

private lemma trace_of_linear (l : List ℕ)
    (h : ∀ i, i+2 < l.length → AP3 (l.getD i 0) (l.getD (i+1) 0) (l.getD (i+2) 0)) :
    trace l = true := by
  induction l using trace.induct with
  | case1 x y z l ih =>
    have hz := h 0 (by simp)
    change AP3 x y z at hz
    change (_ && _) = true
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simpa [AP3, triple, or_assoc] using hz, ih ?_⟩
    intro i hi
    exact h (i+1) (by simp_all)
  | case2 l hl =>
    rcases l with _|⟨x,_|⟨y,_|⟨z,s⟩⟩⟩ <;> first | rfl | exact False.elim (hl x y z s rfl)

private def closes (l : List ℕ) : Bool :=
  triple (l.getD 4 0) (l.getD 5 0) (l.getD 0 0) &&
  triple (l.getD 5 0) (l.getD 0 0) (l.getD 1 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma search : (paths 6).any closes = false := by decide +kernel

theorem no_six_in_eight {l : List ℕ} (hl : l.length = 6) (hd : l.Nodup)
    (hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 8) (hg : Good l) : False := by
  have ht := trace_of_linear l fun i hi => by
    simpa only [Nat.mod_eq_of_lt (by omega : i+1 < l.length), Nat.mod_eq_of_lt hi] using
      hg i (by omega)
  have hm := mem_paths hd hb ht
  rw [hl] at hm
  have h10 := hg 4 (by omega)
  have h11 := hg 5 (by omega)
  have hc : closes l = true := by
    simpa [closes, triple, AP3, hl, or_assoc] using And.intro h10 h11
  have := List.any_eq_true.mpr ⟨l, hm, hc⟩
  simp [search] at this

private theorem len_le {n : ℕ} {l : List ℕ} (hd : l.Nodup) (hr : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) :
    l.length ≤ n := by
  have hs : l.toFinset ⊆ Finset.Icc 1 n := by
    intro x hx
    exact Finset.mem_Icc.mpr (hr x (List.mem_toFinset.mp hx))
  simpa [List.toFinset_card_of_nodup hd] using Finset.card_le_card hs

theorem first_values (n : ℕ) (hn : n ≤ 8) : a n = if n < 3 then 0 else 3 := by
  split_ifs with h
  · have := BarkerDivisibility.upper_bound n
    omega
  apply le_antisymm
  · unfold a
    apply csSup_le'
    rintro k ⟨l, hd,hr,rfl,hl,hg⟩
    have hb := len_le hd hr
    have h3 := BarkerDivisibility.three_dvd_length hl hd hg
    by_contra! hh
    apply no_six_in_eight (by omega) hd _ hg
    exact fun x hx => ⟨(hr x hx).1, (hr x hx).2.trans hn⟩
  · unfold a
    apply le_csSup
    · refine ⟨n,?_⟩
      rintro k ⟨l,hd,hr,rfl,_⟩
      exact len_le hd hr
    · refine ⟨[1,2,3],by decide,?_,rfl,by decide,?_⟩
      · intro x hx
        simp at hx
        omega
      · intro i hi
        simp at hi
        interval_cases i <;> unfold AP3 <;> decide

/-- The 39 externally certified finite nonexistence claims. -/
def Exclusions : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 234 → 6 ∣ n →
  ∀ l : List ℕ, l.length = n → l.Nodup → (∀ x ∈ l, 1 ≤ x ∧ x ≤ n) → ¬ Good l

/-- Corrected value, including the small exceptions at seven and eight. -/
def answer (n : ℕ) : ℕ := 3*(n/3) -
  (if (6 ≤ n ∧ n ≤ 8) ∨ (6 ≤ n ∧ n ≤ 234 ∧ n%6 = 0) then 3 else 0)

theorem exact_of_exclusions (ex : Exclusions) (n : ℕ) : a n = answer n := by
  by_cases hsm : n ≤ 8
  · rw [first_values n hsm]
    unfold answer
    split_ifs <;> omega
  by_cases hlarge : 235 ≤ n
  · rw [corrected_formula hlarge]
    unfold answer
    split_ifs <;> omega
  by_cases hres : n%6 = 0
  · have h6 : 6 ∣ n := Nat.dvd_of_mod_eq_zero hres
    have hval : answer n = n-3 := by unfold answer; split_ifs <;> omega
    rw [hval]
    apply le_antisymm
    · unfold a
      apply csSup_le'
      rintro k ⟨l,hd,hr,rfl,hl,hg⟩
      have hb := len_le hd hr
      have hd3 := BarkerDivisibility.three_dvd_length hl hd hg
      by_contra! hh
      exact ex n (by omega) (by omega) h6 l (by omega) hd hr hg
    · have h := full_odd ((n-12)/6)
      have eq : 9+6*((n-12)/6) = n-3 := by omega
      rw [eq] at h
      exact h.ge.trans (mono (by omega))
  · rw [exact_off_six (by omega) hres]
    unfold answer
    split_ifs <;> omega

/-- Barker's recurrence fails exactly twice in its proposed range. -/
theorem recurrence_iff (ex : Exclusions) {n : ℕ} (hn : 15 < n) :
    (a n + a (n-7) = a (n-1) + a (n-6)) ↔ n ≠ 240 ∧ n ≠ 241 := by
  simp only [exact_of_exclusions ex, answer]
  split_ifs <;> omega

end BarkerExact
