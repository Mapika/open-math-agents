import OMAStatements.S_oeis_a356903

/-!
# Shannon’s greedy divisor-count coprimality permutation

STATUS: PARTIAL formalization. Two classical-style estimates for counts of integers
of bounded divisor count imply Scott R. Shannon’s 2022 permutation conjecture.
Record steps control the range of the sequence, and previous-term coprimality forces
multiples of every prime to have density zero among its indices. The accompanying
written proof establishes the two estimates from PNT and Mertens' prime harmonic sum.
Source: https://oeis.org/A356903
-/

namespace Shannon
open OMA.S_oeis_a356903

private def Admissible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ ∀ j, j < m.divisors.card → j < l.length → Nat.Coprime m (l.getD j 0)

theorem next_le {l : List ℕ} {m : ℕ} (hm : Admissible l m) : next l ≤ m :=
  Nat.sInf_le (s := {x : ℕ | Admissible l x}) hm

private theorem next_spec {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    Admissible l (next l) := by
  change sInf {x : ℕ | Admissible l x} ∈ {x : ℕ | Admissible l x}
  apply Nat.sInf_mem
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (l.sum + 1)
  refine ⟨p, hp.pos, fun hm => ?_, fun j _ hj => ?_⟩
  · have := List.le_sum_of_mem hm
    omega
  · rw [List.getD_eq_getElem _ _ hj, hp.coprime_iff_not_dvd]
    have hm := List.getElem_mem hj
    have := List.le_sum_of_mem hm
    exact fun hd => (by omega : ¬p ≤ l[j]).elim (Nat.le_of_dvd (hl _ hm) hd)

theorem terms_pos (k) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x; exact (next_spec ih).1
    · exact ih _ hx

theorem terms_length (k) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private noncomputable def term : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k+3 => next (terms k)

private theorem terms_get (k j : ℕ) (hj : j < k+2) :
    (terms k).getD j 0 = term (k+2-j) := by
  induction k generalizing j with
  | zero =>
    interval_cases j <;> rfl
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [terms, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub] using
        ih j (by omega)

private theorem a_eq_term (n : ℕ) : a n = term n := by
  by_cases hn : n = 0
  · subst n; rfl
  · simp only [a, if_neg hn]
    have h : n - 1 < (terms n).reverse.length := by simp [terms_length]; omega
    rw [List.getD_eq_getElem _ _ h, List.getElem_reverse]
    rw [← List.getD_eq_getElem (terms n) 0 (by rw [terms_length]; omega)]
    rw [terms_length, terms_get n _ (by omega)]
    congr 1; omega

theorem get_previous (k j : ℕ) (hj : j < k+2) :
    (terms k).getD j 0 = a (k+2-j) := (terms_get k j hj).trans (a_eq_term _).symm

theorem next_term (k : ℕ) : a (k+3) = next (terms k) := a_eq_term _

@[simp] theorem a_one : a 1 = 1 := a_eq_term _
@[simp] theorem a_two : a 2 = 2 := a_eq_term _

theorem earlier_mem {k s : ℕ} (hs : 0 < s) (hk : s ≤ k+2) : a s ∈ terms k := by
  have hj : k+2-s < k+2 := by omega
  have hg := get_previous k (k+2-s) hj
  have hr : k+2-(k+2-s) = s := by omega
  rw [hr, List.getD_eq_getElem _ _ (by rw [terms_length]; omega)] at hg
  exact hg ▸ List.getElem_mem _

theorem mem_terms {k x : ℕ} : x ∈ terms k ↔ ∃ s, 0 < s ∧ s ≤ k+2 ∧ a s = x := by
  constructor
  · intro hx
    obtain ⟨⟨i, hi⟩, he⟩ := List.mem_iff_get.mp hx
    have ht : i < k+2 := by simpa [terms_length] using hi
    refine ⟨k+2-i, by omega, by omega, ?_⟩
    rw [← get_previous k i ht, List.getD_eq_getElem _ _ hi]
    exact he
  · rintro ⟨s, hs, hk, rfl⟩
    exact earlier_mem hs hk

theorem positive {n : ℕ} (hn : 0 < n) : 0 < a n :=
  terms_pos n _ (earlier_mem hn (by omega))

theorem injective_pos : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  suffices step : ∀ s t, 0 < s → s < t → a s ≠ a t by
    intro s hs t ht he
    rcases lt_trichotomy s t with h | h | h
    · exact (step s t hs h he).elim
    · exact h
    · exact (step t s ht h he.symm).elim
  intro s t hs hst
  by_cases ht : t < 3
  · have h : s = 1 ∧ t = 2 := by omega
    simp [h.1,h.2]
  · obtain ⟨k, rfl⟩ : ∃ k, t = k+3 := ⟨t-3, by omega⟩
    rw [next_term]
    intro he
    exact (next_spec (terms_pos k)).2.1 (he ▸ earlier_mem hs (by omega))

theorem spacing {p s t : ℕ} (hp : p.Prime) (hs : 0 < s) (hlt : s < t)
    (hps : p ∣ a s) (hpt : p ∣ a t) : (a t).divisors.card < t-s := by
  by_contra! hh
  by_cases ht : t < 3
  · have hs1 : s = 1 := by omega
    simp [hs1] at hps
    exact hp.ne_one hps
  · obtain ⟨k, rfl⟩ : ∃ k, t = k+3 := ⟨t-3, by omega⟩
    let j := k+2-s
    have hj : j < k+2 := by dsimp [j]; omega
    have hjd : j < (next (terms k)).divisors.card := by rw [← next_term]; dsimp [j]; omega
    have hc := (next_spec (terms_pos k)).2.2 j hjd (by rwa [terms_length])
    rw [get_previous _ _ hj, ← next_term] at hc
    have : k+2-j = s := by dsimp [j]; omega
    rw [this] at hc
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpt hps)

end Shannon


namespace Shannon
open OMA.S_oeis_a356903 Filter
noncomputable section

private def count (p n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => p ∣ a (i+1))).card

theorem exists_stretch (h : ∀ p : ℕ, p.Prime → ∀ D : ℕ, ∃ N, ∀ n ≥ N, D * count p n ≤ n)
    {m w : ℕ} (hm : 0 < m) (hw : 0 < w) (L : ℕ) :
    ∃ b ≥ L, ∀ j < w, m.Coprime (a (b+j+1)) := by
  classical
  let P := m.primeFactors
  let D := 2*(P.card+1)*w
  have hev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, D * count p n ≤ n := by
    rw [eventually_all_finset]
    intro p hp
    exact eventually_atTop.mpr (h p (Nat.mem_primeFactors.mp hp).1 D)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let k := N + L + 1
  let n := (2*k)*w
  have hk : 0 < k := by dsimp [k]; omega
  have hnk : k ≤ n := by dsimp [n]; nlinarith
  have hL : L ≤ k*w := by dsimp [k]; nlinarith
  have hsum : D * (∑ p ∈ P, count p n) ≤ P.card*n := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ P, n := Finset.sum_le_sum (fun p hp => hN n (by dsimp [k] at hnk; omega) p hp)
      _ = _ := by simp
  let bad := (Finset.range n).filter (fun i => ¬ m.Coprime (a (i+1)))
  have hcard : bad.card ≤ ∑ p ∈ P, count p n := by
    let I := fun p => (Finset.range n).filter (fun i => p ∣ a (i+1))
    apply le_trans (Finset.card_le_card (t := P.biUnion I) ?_) (Finset.card_biUnion_le)
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨p, hp, hpm, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hi2
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩,
      Finset.mem_filter.mpr ⟨hi1,hpa⟩⟩
  by_contra! hf
  have obtain_hit : ∀ i : ℕ, ∃ j < w, ¬m.Coprime (a ((k+i)*w+j+1)) := by
    intro i
    apply hf
    calc
      L ≤ k*w := hL
      _ ≤ (k+i)*w := Nat.mul_le_mul_right w (by omega)
  choose hit hlt hbad using obtain_hit
  let f := fun i : ℕ => (k+i)*w + hit i
  have hmap : Set.MapsTo f (Finset.range k) bad := by
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hbad i⟩
    dsimp [f,n]
    have hle := Nat.mul_le_mul_right w (show k+i+1 ≤ 2*k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    exact lt_of_lt_of_le (Nat.add_lt_add_left (hlt i) _) hle
  have hinj : Function.Injective f := by
    intro i j he
    have div (x : ℕ) : f x / w = k+x := by
      dsimp [f]; rw [Nat.mul_comm (k+x), Nat.mul_add_div hw, Nat.div_eq_of_lt (hlt x), Nat.add_zero]
    have eq := congrArg (· / w) he
    simpa [div] using eq
  have hcount := Finset.card_le_card_of_injOn f hmap hinj.injOn
  rw [Finset.card_range] at hcount
  have hcontr := (Nat.mul_le_mul_left D (hcount.trans hcard)).trans hsum
  dsimp [D,n] at hcontr
  nlinarith [Nat.mul_pos hk hw]

theorem injective : Function.Injective a := by
  intro i j h
  by_cases hi : i = 0
  · subst i
    by_contra hne
    have hh := positive (n := j) (by omega)
    have hz : a 0 = 0 := rfl
    omega
  by_cases hj : j = 0
  · subst j
    have hh := positive (n := i) (by omega)
    have hz : a 0 = 0 := rfl
    omega
  exact injective_pos (by exact Nat.one_le_iff_ne_zero.mpr hi)
    (by exact Nat.one_le_iff_ne_zero.mpr hj) h

theorem of_sparse (h : ∀ p : ℕ, p.Prime → ∀ D : ℕ, ∃ N, ∀ n ≥ N, D * count p n ≤ n) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun n hn => positive hn, injective_pos, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_contra hmissing
  have hmiss (s : ℕ) (hs : 0 < s) : a s ≠ m := fun he => hmissing ⟨s,hs,he⟩
  have ht : Tendsto a atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using injective.tendsto_cofinite
  obtain ⟨L, hL⟩ := tendsto_atTop_atTop.mp ht (m+1)
  obtain ⟨b, hb, hc⟩ := exists_stretch h hm (show 0 < m.divisors.card+1 by omega) (L+3)
  let k := b + m.divisors.card - 2
  have hsize : k+2 = b+m.divisors.card := by dsimp [k]; omega
  have ha : Admissible (terms k) m := by
    refine ⟨hm, ?_, ?_⟩
    · intro hmem
      obtain ⟨s,hs,_,he⟩ := mem_terms.mp hmem
      exact hmiss s hs he
    · intro j hj hlen
      rw [get_previous k j (by rwa [terms_length] at hlen), hsize]
      have hrewrite : b + m.divisors.card - j = b + (m.divisors.card-1-j) + 1 := by omega
      rw [hrewrite]
      exact hc _ (by omega)
  have hle := next_le ha
  rw [← next_term] at hle
  have hlarge := hL (k+3) (by omega)
  omega

end
end Shannon

open Finset
namespace ShannonEstimates

private def small (a : ℕ → ℕ) (B n : ℕ) : Finset ℕ :=
  (range n).filter fun i => (a (i+1)).divisors.card ≤ B

private def multiples (a : ℕ → ℕ) (p n : ℕ) : Finset ℕ :=
  (range n).filter fun i => p ∣ a (i+1)

theorem sparse_multiples {a : ℕ → ℕ}
    (spacing : ∀ p s t, Nat.Prime p → 0<s → s<t → p∣a s → p∣a t →
      (a t).divisors.card < t-s)
    (rare : ∀ B D : ℕ, ∃ N, ∀ n ≥ N, D*(small a B n).card ≤ n)
    (p : ℕ) (hp : p.Prime) (D : ℕ) :
    ∃ N, ∀ n ≥ N, D*(multiples a p n).card ≤ n := by
  by_cases hD : D=0
  · subst D; simp
  let B := 4*D
  have hB : 0<B := by dsimp [B]; omega
  obtain ⟨N,hN⟩ := rare B (2*D)
  refine ⟨max N B, ?_⟩
  intro n hn
  have hBn : B≤n := (le_max_right ..).trans hn
  have hrare := hN n ((le_max_left ..).trans hn)
  let S := (multiples a p n).filter fun i => B < (a (i+1)).divisors.card
  have hsep {i j : ℕ} (hi : i∈S) (hj : j∈S) (hlt : i<j) : B < j-i := by
    obtain ⟨hi,_⟩ := mem_filter.mp hi
    obtain ⟨hj,hlarge⟩ := mem_filter.mp hj
    have hh := spacing p (i+1) (j+1) hp (by omega) (by omega)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
    omega
  have hq {i j : ℕ} (hi : i∈S) (hj : j∈S) (he : i/B=j/B) : i=j := by
    have hm1 := Nat.mod_lt i hB
    have hm2 := Nat.mod_lt j hB
    have ha := Nat.mod_add_div i B
    have hb := Nat.mod_add_div j B
    rw [he] at ha
    rcases lt_trichotomy i j with h|h|h
    · have := hsep hi hj h; omega
    · exact h
    · have := hsep hj hi h; omega
  have hcount : S.card ≤ n/B+1 := by
    have hsub : S.image (fun i => i/B) ⊆ range (n/B+1) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hil : i<n := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
      exact mem_range.mpr (by have := Nat.div_le_div_right (c:=B) (Nat.le_of_lt hil); omega)
    have hc : (S.image (fun i => i/B)).card=S.card := card_image_of_injOn (fun _ hi _ hj he => hq hi hj he)
    simpa [hc] using card_le_card hsub
  have hpartition : multiples a p n ⊆ small a B n ∪ S := by
    intro i hi
    by_cases hh : B < (a (i+1)).divisors.card
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hh⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,by omega⟩)
  have htotal := (card_le_card hpartition).trans (card_union_le (small a B n) S)
  have hmult := Nat.mul_le_mul_left B hcount
  rw [Nat.mul_add] at hmult
  have hdiv := Nat.mul_div_le n B
  have hbound : (2*D)*S.card ≤ n := by
    dsimp [B] at hBn hmult hdiv ⊢
    nlinarith [Nat.div_mul_le_self n (4*D)]
  have hscaled := Nat.mul_le_mul_left D htotal
  nlinarith
end ShannonEstimates

open Finset
namespace ShannonEstimates
open OMA.S_oeis_a356903

private noncomputable def values (n : ℕ) := (range n).image fun i => a (i+1)

theorem value_card (n : ℕ) : (values n).card=n := by
  simpa [values] using @Finset.card_image_of_injOn ℕ ℕ (range n) (fun i => a (i+1)) _ (by
    intro i _ j _ he
    have := Shannon.injective_pos (x₁:=i+1) (x₂:=j+1) (by simp) (by simp) he
    omega)

private def restricted (B x : ℕ) := (Icc 1 x).filter fun t => t.divisors.card ≤ B

private def eligible (L x : ℕ) (l : List ℕ) := (Icc 1 x).filter fun t =>
  t.divisors.card ≤ L ∧ ∀ y ∈ l, Nat.Coprime t y

private def scale (B x : ℕ) := x * (Nat.log 2 (Nat.log 2 x))^B

theorem records (n : ℕ) (hn : 3 ≤ n) :
    ∃ x ≥ n, (∀ z ∈ values n, z ≤ x) ∧ ∀ L, ∃ l : List ℕ, l.length ≤ L ∧
      (∀ z ∈ l, 0 < z ∧ z ≤ x) ∧ eligible L x l ⊆ values n := by
  have hv : (values n).Nonempty := ⟨a (0+1),mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  let x := (values n).max' hv
  have htop : ∀ z ∈ values n, z≤x := fun z h => le_max' _ _ h
  have hx : n ≤ x := by
    have hsub : values n ⊆ Icc 1 x := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr ⟨Shannon.positive (by omega),htop _ hz⟩
    simpa [value_card,Nat.card_Icc] using card_le_card hsub
  refine ⟨x,hx,htop,?_⟩
  have mx : x∈values n := max'_mem _ _
  obtain ⟨i,hi,he⟩ := mem_image.mp mx
  have hi' := mem_range.mp hi
  have hi2 : 2 ≤ i := by
    by_contra! h
    interval_cases i <;> simp at he <;> omega
  obtain ⟨k,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
  change a (k+3)=x at he
  intro L
  let l := (terms k).take L
  have hprefix {z} (hz : z ∈ terms k) : z∈values n := by
    obtain ⟨s,hs,hs',rfl⟩ := Shannon.mem_terms.mp hz
    exact mem_image.mpr ⟨s-1,mem_range.mpr (by omega),by congr 1; omega⟩
  refine ⟨l,by simp [l],?_,?_⟩
  · intro z hz
    have hh := List.mem_of_mem_take hz
    exact ⟨Shannon.terms_pos _ z hh,htop _ (hprefix hh)⟩
  · intro z hz
    obtain ⟨hzx,hdiv,hcop⟩ := mem_filter.mp hz
    obtain ⟨hzpos,hzle⟩ := mem_Icc.mp hzx
    by_cases used : z∈terms k
    · exact hprefix used
    have had : Shannon.Admissible (terms k) z := by
      refine ⟨hzpos,used,?_⟩
      intro j hj hlen
      apply hcop
      have hjl : j < l.length := by simp [l]; omega
      simpa [l,List.getElem?_eq_getElem hlen,List.getD] using (List.getElem_mem (l:=l) hjl)
    have hsmall := Shannon.next_le had
    rw [← Shannon.next_term,he] at hsmall
    exact (Nat.le_antisymm hzle hsmall) ▸ mx

theorem rare_of_counts
    (upper : ∀ B, ∃ C X : ℕ, ∀ x ≥ X, (restricted B x).card * Nat.log 2 x ≤ C*scale B x)
    (lower : ∀ B E, ∃ L X : ℕ, ∀ x ≥ X, ∀ l : List ℕ, l.length ≤ L →
      (∀ z∈l, 0<z ∧ z≤x) → E*scale B x ≤ (eligible L x l).card * Nat.log 2 x)
    (B D : ℕ) : ∃ N, ∀ n ≥ N, D*(small a B n).card ≤ n := by
  obtain ⟨C,U,hu⟩ := upper B
  obtain ⟨L,V,hl⟩ := lower B (D*C)
  refine ⟨max 3 (max U V),?_⟩
  intro n hn
  have hn3 : 3≤n := (le_max_left ..).trans hn
  obtain ⟨x,hx,htop,hr⟩ := records n hn3
  obtain ⟨l,hlL,hlx,inc⟩ := hr L
  have hU := hu x (by omega)
  have hV := hl x (by omega) l hlL hlx
  have hN : (eligible L x l).card ≤ n := by simpa [value_card] using card_le_card inc
  have hbad : (small a B n).card ≤ (restricted B x).card := by
    apply card_le_card_of_injOn (fun i => a (i+1))
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Shannon.positive (by omega),htop _ (mem_image.mpr ⟨i,hi,rfl⟩)⟩,hb⟩
    · intro i hi j hj he
      have := Shannon.injective_pos (x₁:=i+1) (x₂:=j+1) (by simp) (by simp) he
      omega
  have logpos : 0<Nat.log 2 x := Nat.log_pos (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ logpos
  calc
    D*(small a B n).card*Nat.log 2 x ≤ D*((restricted B x).card*Nat.log 2 x) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbad)
    _ ≤ D*(C*scale B x) := Nat.mul_le_mul_left _ hU
    _ = D*C*scale B x := (Nat.mul_assoc ..).symm
    _ ≤ _ := hV.trans (Nat.mul_le_mul_right _ hN)
end ShannonEstimates

open Finset
namespace ShannonEstimates

private def rough (L x : ℕ) := (Icc 1 x).filter fun t =>
  t.divisors.card ≤ L ∧ ∀ p ∈ t.primeFactors, (Nat.log 2 x)^2 < p

theorem prime_card_le_log {t : ℕ} (ht : 0<t) :
    t.primeFactors.card ≤ Nat.log 2 t := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ t.primeFactors.card = ∏ _p ∈ t.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ t.primeFactors, p := prod_le_prod' (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ t := Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)

theorem delete_bound {L x : ℕ} (hx : 4 ≤ x) {l : List ℕ} (hlen : l.length ≤ L)
    (hw : ∀ z ∈ l, 0<z ∧ z≤x) :
    (rough L x).card * Nat.log 2 x ≤ (eligible L x l).card * Nat.log 2 x + L*x := by
  let h := Nat.log 2 x
  have hh : 0<h := Nat.log_pos (by decide) (by omega)
  let allp := l.toFinset.biUnion Nat.primeFactors
  let large := allp.filter fun p => h^2<p
  let kills := fun p : ℕ => (Icc 1 x).filter fun t => p∣t
  have hall : allp.card ≤ L*h := by
    calc
      allp.card ≤ l.toFinset.card*h := card_biUnion_le_card_mul _ _ _ (by
        intro z hz
        have ⟨h1,h2⟩ := hw z (List.mem_toFinset.mp hz)
        exact (prime_card_le_log h1).trans (Nat.log_mono_right h2))
      _ ≤ L*h := Nat.mul_le_mul_right _ (l.toFinset_card_le.trans hlen)
  have hlarg : large.card ≤ L*h := (card_le_card (filter_subset _ _)).trans hall
  have hkill : (large.biUnion kills).card ≤ (L*h)*(x/(h^2)) := by
    refine (card_biUnion_le_card_mul _ _ (x/h^2) ?_).trans (Nat.mul_le_mul_right _ hlarg)
    intro p hp
    have hlt := (mem_filter.mp hp).2
    have eq : (kills p).card = x/p := by
      rw [← Nat.card_multiples' x p]
      congr 1
      ext i
      simp [kills]
      omega
    rw [eq]
    exact Nat.div_le_div_left (Nat.le_of_lt hlt) (by positivity)
  have inc : rough L x ⊆ eligible L x l ∪ large.biUnion kills := by
    intro t ht
    obtain ⟨hx',hdiv,hr⟩ := mem_filter.mp ht
    by_cases good : ∀ z ∈ l, Nat.Coprime t z
    · exact mem_union_left _ (mem_filter.mpr ⟨hx',hdiv,good⟩)
    · push Not at good
      obtain ⟨z,hz,hbad⟩ := good
      obtain ⟨p,hp,hpt,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
      have htp : p∈t.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpt,by obtain ⟨_,_⟩ := mem_Icc.mp hx'; omega⟩
      have hzp : p∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpz,(hw z hz).1.ne'⟩
      apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨p,mem_filter.mpr ⟨mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr hz,hzp⟩,hr p htp⟩,mem_filter.mpr ⟨hx',hpt⟩⟩
  have hc := (card_le_card inc).trans (card_union_le _ _)
  calc
    (rough L x).card * h ≤ ((eligible L x l).card + (large.biUnion kills).card)*h := Nat.mul_le_mul_right _ hc
    _ ≤ (eligible L x l).card*h + (L*h)*(x/h^2)*h := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkill) _
    _ = (eligible L x l).card*h + L*((x/h^2)*h^2) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self x (h^2))) _

theorem uniform_from_rough
    (abundance : ∀ B E : ℕ, ∃ X, ∀ x ≥ X,
      E*scale B x ≤ (rough (2^(B+2)) x).card * Nat.log 2 x)
    (B E : ℕ) : ∃ L X : ℕ, ∀ x ≥ X, ∀ l : List ℕ, l.length ≤ L →
      (∀ z ∈ l, 0<z ∧ z≤x) → E*scale B x ≤ (eligible L x l).card * Nat.log 2 x := by
  let L := 2^(B+2)
  obtain ⟨X,hX⟩ := abundance B (E+L)
  refine ⟨L,max X 4,?_⟩
  intro x hx l hl hw
  have hx4 : 4 ≤ x := (le_max_right ..).trans hx
  have h1 := hX x ((le_max_left ..).trans hx)
  have h2 := delete_bound hx4 hl hw
  have hbase : 2≤Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hh := Nat.log_pos (b:=2) (by decide) hbase
  have hxscale : x ≤ scale B x := by
    dsimp [scale]; simpa using Nat.mul_le_mul_left x (show 1≤(Nat.log 2 (Nat.log 2 x))^B from Nat.one_le_pow _ _ hh)
  change (E+L)*scale B x ≤ (rough L x).card * Nat.log 2 x at h1
  have h3 := Nat.mul_le_mul_left L hxscale
  rw [Nat.add_mul] at h1
  omega
end ShannonEstimates
namespace OMA.R_oeis_a356903_R1

/-- A fixed divisor-count cutoff has the classical fixed-order almost-prime upper estimate. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ C X : ℕ, ∀ x ≥ X,
    ((Finset.Icc 1 x).filter (fun t : ℕ => t.divisors.card ≤ B)).card * Nat.log 2 x ≤
    C * (x * (Nat.log 2 (Nat.log 2 x))^B)

/-- A fixed-order rough almost-prime estimate. For sufficiently large x, bounded-divisor
numbers with no prime factor below the squared binary logarithm exceed any prescribed
multiple of the lower-order counting scale. -/
def H2 : Prop :=
  ∀ B E : ℕ, ∃ X : ℕ, ∀ x ≥ X,
    E*(x*(Nat.log 2 (Nat.log 2 x))^B) ≤
      ((Finset.Icc 1 x).filter (fun t : ℕ => t.divisors.card ≤ 2^(B+2) ∧
        ∀ p ∈ t.primeFactors, (Nat.log 2 x)^2 < p)).card * Nat.log 2 x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356903.main := by
  intro upper lower
  apply Shannon.of_sparse
  exact ShannonEstimates.sparse_multiples
    (fun p s t hp hs ht hps hpt => Shannon.spacing hp hs ht hps hpt)
    (ShannonEstimates.rare_of_counts upper (ShannonEstimates.uniform_from_rough lower))
end OMA.R_oeis_a356903_R1
