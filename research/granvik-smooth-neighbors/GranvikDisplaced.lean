import OMAStatements.S_oeis_a277439

/-!
STATUS: PARTIAL. A displaced large prime settles new cases of Granvik’s A277439. The original nearest-neighbor test, including the valuation and reach lemmas used here, was published in Mapika/open-math-agents at b201c955af5a430be45f8f4d7c90bb75bd941f97. The formalization of Mats Granvik’s original rational sequence is due to Sudharsan Rajendiran.
-/

namespace Granvik
open OMA.S_oeis_a277439
def ix (n : ℕ) := Finset.Icc 1 (n-1)
def factor (m i : ℕ) : ℚ := if i+1 ∣ m then c (m/(i+1)) else 1
def term (p m i : ℕ) : ℤ := if i+1 ∣ m then padicValRat p (c (m/(i+1))) else 0
def column (p n m : ℕ) : ℤ := ∑ i ∈ ix n, term p m i
abbrev val (p n : ℕ) : ℤ := padicValRat p (c n)

theorem child_lt {n m i : ℕ} (hn : 2 ≤ n) (hm : m ≤ n+1) (hi : i ∈ ix n) :
    m/(i+1) < n := by
  obtain ⟨hi, _⟩ := Finset.mem_Icc.mp hi
  apply (Nat.div_lt_iff_lt_mul (by omega)).2
  nlinarith [Nat.mul_le_mul_left n hi]

theorem c_expand {n : ℕ} (hn : 2 ≤ n) :
    c n = n / (∏ i ∈ ix n, factor (n+1) i) / (∏ i ∈ ix n, factor (n-1) i) := by
  conv_lhs => rw [c]
  congr 1
  · congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [dif_pos (child_lt hn (by omega : n+1≤n+1) hi)]
    rfl
  · apply Finset.prod_congr rfl
    intro i hi
    rw [dif_pos (child_lt hn (by omega : n-1≤n+1) hi)]
    rfl

theorem c_pos {n : ℕ} (hn : 0<n) : 0<c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      rw [c]
      norm_num
    have hn2 : 2 ≤ n := by omega
    rw [c_expand hn2]
    have aux (m : ℕ) (h0 : 0 < m) (hm : m≤n+1) :
        0 < ∏ i ∈ ix n, factor m i := by
      apply Finset.prod_pos
      intro i hi
      unfold factor
      split
      · rename_i hd
        exact ih _ (child_lt hn2 hm hi) (Nat.div_pos (Nat.le_of_dvd h0 hd) (by omega))
      · norm_num
    exact div_pos (div_pos (by positivity) (aux _ (by omega) (by omega))) (aux _ (by omega) (by omega))

theorem val_prod {ι : Type} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 < f i) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul, ih]
    · exact fun j hj => hf j (Finset.mem_insert_of_mem hj)
    · exact (hf i (Finset.mem_insert_self ..)).ne'
    · exact (Finset.prod_pos (fun j hj => hf j (Finset.mem_insert_of_mem hj))).ne'

theorem val_expand {p n : ℕ} [Fact p.Prime] (hn : 2≤n) :
    val p n = padicValNat p n - column p n (n+1) - column p n (n-1) := by
  have pos (m : ℕ) (h0 : 0 < m) (i : ℕ) (_ : i ∈ ix n) : 0 < factor m i := by
    unfold factor
    split
    · rename_i hd
      exact c_pos (Nat.div_pos (Nat.le_of_dvd h0 hd) (by omega))
    · norm_num
  have eqv (m : ℕ) (h0 : 0 < m) :
      padicValRat p (∏ i ∈ ix n, factor m i) = column p n m := by
    rw [val_prod _ _ _ (pos m h0)]
    unfold column
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hd : i+1 ∣ m <;> simp [term, factor, hd]
  have hp1 := Finset.prod_pos (pos (n+1) (by omega))
  have hp2 := Finset.prod_pos (pos (n-1) (by omega))
  unfold val
  rw [c_expand hn, padicValRat.div (div_pos (by positivity) hp1).ne' hp2.ne',
    padicValRat.div (by positivity) hp1.ne', eqv _ (by omega), eqv _ (by omega), padicValRat.of_nat]

end Granvik

namespace Granvik
open OMA.S_oeis_a277439

structure Reach (p n : ℕ) where
  D : ℕ
  t : ℕ
  E : ℤ
  posD : 0 < D
  post : 0 < t
  dv : p ∣ t
  repr : (n : ℤ) = D*t+E
  lower : -(D : ℤ) < E
  upper : E < (D : ℤ)
  origin : E = 0 → D = 1

def Reach.step {p x n d : ℕ} (h : Reach p x) (hd : 2 ≤ d) {s : ℤ} (hs : s=1 ∨ s= -1)
    (he : (n:ℤ) = d*x+s) : Reach p n where
  D := d*h.D
  t := h.t
  E := d*h.E+s
  posD := Nat.mul_pos (by omega) h.posD
  post := h.post
  dv := h.dv
  repr := by rw [he, h.repr]; push_cast; ring
  lower := by
    have hx := h.lower
    have A : (2:ℤ) ≤ d := by exact_mod_cast hd
    push_cast
    rcases hs with rfl|rfl <;> nlinarith [mul_nonneg (by omega : 0 ≤ (d:ℤ)) (by omega : 0 ≤ h.E+h.D-1)]
  upper := by
    have hx := h.upper
    have A : (2:ℤ) ≤ d := by exact_mod_cast hd
    push_cast
    rcases hs with rfl|rfl <;> nlinarith [mul_nonneg (by omega : 0 ≤ (d:ℤ)) (by omega : 0 ≤ (h.D:ℤ)-h.E-1)]
  origin := by
    intro hzero
    have A : (2:ℤ) ≤ d := by exact_mod_cast hd
    rcases le_or_gt 0 h.E with hpos|hneg
    · rcases eq_or_lt_of_le hpos with h0|h1
      · rw [← h0] at hzero
        rcases hs with rfl|rfl <;> norm_num at hzero
      · rcases hs with rfl|rfl <;> nlinarith [mul_nonneg (by omega : 0 ≤ (d:ℤ)) (by omega : 0 ≤ h.E-1)]
    · rcases hs with rfl|rfl <;> nlinarith [mul_nonneg (by omega : 0 ≤ (d:ℤ)) (by omega : 0 ≤ -h.E-1)]

theorem support {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n)
    (hv : val p n ≠ 0) : Nonempty (Reach p n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p ∣ n
    · exact ⟨⟨1,n,0,by decide,hn,hd,by simp,by decide,by decide,fun _ => rfl⟩⟩
    have hn2 : 2 ≤ n := by
      by_contra! hh
      have he : n=1 := by omega
      subst n
      have hc : c 1=1 := by rw [c]; norm_num
      exact hv (by simp [val,hc])
    have lift (m : ℕ) (s : ℤ) (h0 : 0 < m) (hm : m ≤ n+1) (hs : s=1 ∨ s= -1)
        (hside : (n:ℤ) = m+s) (hcol : column p n m ≠ 0) : Nonempty (Reach p n) := by
      have hex : ∃ i ∈ ix n, term p m i ≠ 0 := by
        by_contra! h
        exact hcol (Finset.sum_eq_zero h)
      obtain ⟨i,hi,ht⟩ := hex
      by_cases divi : i+1 ∣ m
      · rw [term, if_pos divi] at ht
        obtain ⟨hw⟩ := ih _ (child_lt hn2 hm hi) (Nat.div_pos (Nat.le_of_dvd h0 divi) (by omega)) ht
        have he := Nat.mul_div_cancel' divi
        have hnat : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        exact ⟨hw.step (d := i+1) (by omega) hs (by exact_mod_cast (show (n:ℤ) = (↑(i+1):ℤ)*↑(m/(i+1))+s by rw [← Nat.cast_mul,he,hside]))⟩
      · simp [term,divi] at ht
    by_cases hcol : column p n (n+1) = 0
    · have hneg : column p n (n-1) ≠ 0 := by
        intro hz
        exact hv (by simp [val_expand hn2, hcol, hz, padicValNat.eq_zero_of_not_dvd hd])
      apply lift (n-1) 1 (by omega) (by omega) (Or.inl rfl) _ hneg
      omega
    · apply lift (n+1) (-1) (by omega) (by omega) (Or.inr rfl) _ hcol
      omega
end Granvik

namespace Granvik
open OMA.S_oeis_a277439
theorem Reach.cap {p n : ℕ} (h : Reach p n) (hp : 2≤p) (hn : n+1 ≤ p^2) : h.D ≤ p := by
  have ht : p ≤ h.t := Nat.le_of_dvd h.post h.dv
  have lo := h.lower
  have eqn := h.repr
  by_contra! hh
  have a : (p:ℤ)+1 ≤ h.D := by exact_mod_cast hh
  have b : (p:ℤ) ≤ h.t := by exact_mod_cast ht
  have c : (2:ℤ) ≤ p := by exact_mod_cast hp
  have e : (n:ℤ)+1 ≤ (p:ℤ)^2 := by exact_mod_cast hn
  nlinarith [mul_nonneg (by omega : 0 ≤ (h.D:ℤ)) (sub_nonneg.mpr b),
    mul_nonneg (by omega : 0 ≤ (h.D:ℤ)-p-1) (by omega : 0 ≤ (p:ℤ)-1)]

theorem offset {p n y d k : ℕ} (hp : p.Prime) (h3 : 3≤p) (hn : n+1≤p^2)
    (h : Reach p y) (hd : 2≤d) {s r : ℤ} (hs : s=1 ∨ s= -1) (hr : -1 ≤ r ∧ r ≤ 1)
    (he : (n:ℤ) = d*y+s) (hk : (n:ℤ) = p*k+r) : (d:ℤ)*h.E+s = r := by
  let w := h.step hd hs he
  have cap : d*h.D ≤ p := w.cap (by omega) hn
  have hlo : -(↑(d*h.D):ℤ) < (d:ℤ)*h.E+s := w.lower
  have hhi : (d:ℤ)*h.E+s < ↑(d*h.D) := w.upper
  have div : (p:ℤ) ∣ (d:ℤ)*h.E+s-r := by
    obtain ⟨u,hu⟩ := h.dv
    refine ⟨(k:ℤ)-d*h.D*u,?_⟩
    have eqn := h.repr
    rw [hu, Nat.cast_mul] at eqn
    linear_combination hk - he - d*eqn
  have shrink (l : - (p:ℤ) < (d:ℤ)*h.E+s-r) (u : (d:ℤ)*h.E+s-r < p) :
      (d:ℤ)*h.E+s = r := by
    have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by omega)
    omega
  rcases lt_or_eq_of_le cap with hl|hq
  · exact shrink (by omega) (by omega)
  · have dd : d ∣ p := ⟨_,hq.symm⟩
    have eqd : d=p := ((Nat.dvd_prime hp).mp dd).resolve_left (by omega)
    subst d
    have ee : h.D=1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hq)
    have low := h.lower
    have high := h.upper
    rw [ee] at low high
    have ez : h.E=0 := by omega
    apply shrink <;> rw [ez] <;> rcases hs with rfl|rfl <;> omega

theorem divisibility_of_child {p n y d k : ℕ} [hpf : Fact p.Prime] (h3 : 3≤p)
    (hn : n+1≤p^2) (hy : 0<y) (hd : 2≤d) {s r : ℤ} (hs : s=1 ∨ s= -1)
    (hr : -1 ≤ r ∧ r ≤ 1) (he : (n:ℤ) = d*y+s) (hk : (n:ℤ) = p*k+r)
    (hv : val p y ≠ 0) :
    (s=r ∧ p ∣ y) ∨ (d=2 ∧ s ≠ r ∧ (r=1 ∨ r= -1)) := by
  obtain ⟨h⟩ := support hy hv
  have ho := offset hpf.out h3 hn h hd hs hr he hk
  rcases eq_or_ne h.E 0 with h0|h0
  · have hD := h.origin h0
    have hh := h.repr
    rw [h0,hD] at hh
    have eqy : y=h.t := by omega
    exact Or.inl ⟨by simpa [h0] using ho,eqy ▸ h.dv⟩
  · right
    have de : (2:ℤ) ≤ d := by exact_mod_cast hd
    have aux : d=2 ∧ s≠r ∧ (r=1 ∨ r= -1) := by
      rcases hs with rfl|rfl <;> rcases lt_or_gt_of_ne h0 with hl|hl <;>
        have hl' : (d:ℤ)*h.E ≤ -(d:ℤ) ∨ (d:ℤ) ≤ d*h.E := by
          first | exact Or.inl (by nlinarith [mul_nonneg (by omega : 0≤(d:ℤ)) (by omega : 0 ≤ -h.E-1)])
                | exact Or.inr (by nlinarith [mul_nonneg (by omega : 0≤(d:ℤ)) (by omega : 0 ≤ h.E-1)])
      all_goals omega
    exact aux
end Granvik

namespace Granvik
open OMA.S_oeis_a277439

theorem term_cases {p n m k i : ℕ} [Fact p.Prime] (h3 : 3≤p) (hn : n+1 ≤ p^2)
    (hi : i∈ix n) (hm : 0 < m) {s r : ℤ} (hs : s=1 ∨ s= -1) (hr : -1≤r ∧ r≤1)
    (he : (n:ℤ)=m+s) (hk : (n:ℤ)=p*k+r) (hv : term p m i ≠ 0) :
    (s=r ∧ p ∣ m/(i+1)) ∨ (i=1 ∧ s≠r ∧ (r=1 ∨ r= -1)) := by
  by_cases hd : i+1 ∣ m
  · rw [term, if_pos hd] at hv
    have lo := (Finset.mem_Icc.mp hi).1
    have ch := Nat.mul_div_cancel' hd
    have res := divisibility_of_child h3 hn (Nat.div_pos (Nat.le_of_dvd hm hd) (by omega))
      (d:=i+1) (by omega) hs hr (by rwa [← Nat.cast_mul,ch]) hk hv
    rcases res with h|h
    · exact Or.inl h
    · exact Or.inr ⟨by omega,h.2⟩
  · simp [term,hd] at hv

theorem multiple {p n : ℕ} [hpf : Fact p.Prime] (h3 : 3≤p) (h0 : 0<n)
    (hd : p ∣ n) (hn : n+1≤p^2) : val p n=1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left h0
  have hn2 : 2≤p*k := by nlinarith
  have hkl : k<p := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left p h]
  have hk0 : ¬p∣k := fun h => (not_le_of_gt hkl) (Nat.le_of_dvd hk h)
  have zero (m : ℕ) (hm : 0 < m) (s : ℤ) (hs : s=1 ∨ s= -1) (he : (↑(p*k):ℤ)=m+s) :
      column p (p*k) m=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hv
    have h := term_cases h3 hn hi hm hs (r:=0) (by decide) he (k:=k) (by simp) hv
    rcases hs with rfl|rfl <;> simp_all
  rw [val_expand hn2, zero (p*k+1) (by omega) (-1) (Or.inr rfl) (by omega),
    zero (p*k-1) (by omega) 1 (Or.inl rfl) (by omega), padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd hk0,padicValNat.self (by omega)]
  norm_num

def indices (k : ℕ) := (ix k).filter (fun i => i+1 ∣ k)
abbrev count (k : ℕ) := (indices k).card

theorem count_mono_strict {k j : ℕ} (hj : 0<j) (hd : j∣k) (hlt : j<k) :
    count j < count k := by
  have hsub : indices j ⊆ indices k := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    obtain ⟨aa,ab⟩ := Finset.mem_Icc.mp a
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨aa, by omega⟩, b.trans hd⟩
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩)
  intro he
  have w : k-1 ∈ indices k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩, by
    rw [Nat.sub_add_cancel (by omega : 1≤k)]⟩
  rw [← he] at w
  have blo := (Finset.mem_Icc.mp (Finset.mem_filter.mp w).1).2
  omega

theorem hit {p n k : ℕ} [Fact p.Prime] (h3 : 3≤p) (hk : 0<k) (hn : n+1≤p^2)
    {r : ℤ} (hr : r=1 ∨ r= -1) (he : (n:ℤ)=p*k+r) :
    column p n (p*k)=count k := by
  have hk2 : k≤n := by rcases hr with rfl|rfl <;> nlinarith
  have h2 : 2≤n := by rcases hr with rfl|rfl <;> nlinarith
  have hm : 0<p*k := Nat.mul_pos (by omega) hk
  have hb : p*k ≤ n+1 := by rcases hr with rfl|rfl <;> omega
  have hh : ∀ i∈ix n, term p (p*k) i = if i+1∣k then 1 else 0 := by
    intro i hi
    split
    · rename_i d
      have dp := d.trans (dvd_mul_left k p)
      rw [term, if_pos dp, Nat.mul_div_assoc p d]
      apply multiple h3
      · exact Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd hk d) (by omega))
      · exact dvd_mul_right p _
      · rw [← Nat.mul_div_assoc p d]
        have lo := child_lt h2 hb hi
        omega
    · rename_i d
      by_contra ht
      have sel := term_cases h3 hn hi hm hr (r:=r) (by rcases hr with rfl|rfl <;> decide)
        (by simpa using he) he ht
      have can := sel.elim And.right (fun bad => (bad.2.1 rfl).elim)
      have divi : i+1∣p*k := by by_contra h; simp [term,h] at ht
      obtain ⟨u,hu⟩ := can
      have hh := Nat.mul_div_cancel' divi
      rw [hu] at hh
      exact d ⟨u, Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (by nlinarith [hh])⟩
  rw [column, Finset.sum_congr rfl hh, Finset.sum_boole]
  congr 1
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  simp only [indices,Finset.mem_filter,ix,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨a,by have := Nat.le_of_dvd hk c; omega⟩,c⟩
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨a,by omega⟩,c⟩

theorem other {p n m k : ℕ} [Fact p.Prime] (hn2 : 2≤n) (h3 : 3≤p) (hn : n+1≤p^2)
    (hm : 0 < m) {s r : ℤ} (hs : s=1 ∨ s= -1) (hr : -1≤r ∧ r≤1)
    (hne : s≠r) (he : (n:ℤ)=m+s) (hk : (n:ℤ)=p*k+r) :
    column p n m=term p m 1 := by
  apply Finset.sum_eq_single
  · intro i hi hne1
    by_contra h
    exact (term_cases h3 hn hi hm hs hr he hk h).elim (fun h => hne h.1) (fun h => hne1 h.1)
  · exact fun h => (h (Finset.mem_Icc.mpr ⟨by decide,by omega⟩)).elim
end Granvik

namespace Granvik
open OMA.S_oeis_a277439

theorem neigh_zero {p n k : ℕ} (hp : 2≤p) {r : ℤ} (hr : r=1 ∨ r= -1)
    (he : (n:ℤ)=p*k+r) : padicValNat p n=0 := by
  apply padicValNat.eq_zero_of_not_dvd
  rintro ⟨a,ha⟩
  have hh : (p:ℤ) ∣ r := ⟨(a:ℤ)-k,by rw [ha,Nat.cast_mul] at he; linarith only [he, mul_sub (p:ℤ) a k]⟩
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by rcases hr with rfl|rfl <;> omega)
  omega

theorem linearise {p n k : ℕ} [Fact p.Prime] (hk : 0<k) (h3 : 3≤p) (hn : n+1≤p^2)
    {r : ℤ} (hr : r=1 ∨ r= -1) (he : (n:ℤ)=p*k+r) :
    ∃ m : ℕ, 0 < m ∧ (m:ℤ)=p*k+2*r ∧
      val p n = -(count k:ℤ)-term p m 1 := by
  have h2 : 2≤n := by rcases hr with rfl|rfl <;> nlinarith
  have eqn := val_expand (p:=p) h2
  rw [neigh_zero (by omega) hr he, Nat.cast_zero, zero_sub] at eqn
  have card := hit h3 hk hn hr he
  rcases hr with rfl|rfl
  · refine ⟨n+1,by omega,by push_cast; linarith,?_⟩
    have hm : n-1=p*k := by exact_mod_cast (by push_cast; omega : (↑(n-1):ℤ)=↑(p*k))
    have eqo := other h2 h3 hn (m:=n+1) (by omega) (s:=-1) (Or.inr rfl)
      (r:=1) (by decide) (by decide) (by omega) he
    rw [eqo,hm,card] at eqn
    omega
  · have hplus : n+1=p*k := by exact_mod_cast (by push_cast; omega : (↑(n+1):ℤ)=↑(p*k))
    refine ⟨n-1,by omega,by rw [Nat.cast_sub (by omega : 1≤n)]; push_cast; linarith,?_⟩
    have eqo := other h2 h3 hn (m:=n-1) (by omega) (s:=1) (Or.inl rfl)
      (r:=-1) (by decide) (by decide) (by omega) he
    rw [eqo,hplus,card] at eqn
    exact eqn

theorem neg {p : ℕ} [pf : Fact p.Prime] (h3 : 3≤p) (k : ℕ) (hk : 0<k)
    (n : ℕ) (hn : n+1≤p^2) (r : ℤ) (hr : r=1 ∨ r= -1) (he : (n:ℤ)=p*k+r) :
    -(count k:ℤ) ≤ val p n ∧ val p n ≤ 0 ∧ (2≤k → val p n < 0) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    obtain ⟨m,hm,hmk,eqn⟩ := linearise hk h3 hn hr he
    unfold term at eqn
    change val p n= -(count k:ℤ) - (if 2∣m then val p (m/2) else 0) at eqn
    by_cases hd : 2∣m
    · rw [if_pos hd] at eqn
      obtain ⟨y,hy⟩ := hd
      have hye : m/2=y := by omega
      rw [hye] at eqn
      have hmult : 2∣p*k := by
        have hx : (2:ℤ) ∣ (p:ℤ)*k := ⟨(y:ℤ)-r,by rw [hy,Nat.cast_mul] at hmk; push_cast at hmk; linarith⟩
        exact_mod_cast hx
      have heven : 2∣k := (Nat.prime_two.dvd_mul.mp hmult).resolve_left (by
        intro hh
        have t := ((Nat.dvd_prime pf.out).mp hh).resolve_left (by decide)
        omega)
      obtain ⟨j,hj⟩ := heven
      have j0 : 0<j := by omega
      have jl : j<k := by omega
      have hyj : (y:ℤ)=p*j+r := by
        rw [hj,hy] at hmk
        push_cast at hmk
        linarith
      have hyn : y+1≤p^2 := by
        have : y≤n := by rcases hr with rfl|rfl <;> nlinarith
        omega
      obtain ⟨lo,up,_⟩ := ih j jl j0 y hyn hyj
      have small := count_mono_strict j0 (show j∣k by rw [hj]; exact dvd_mul_left ..) jl
      omega
    · rw [if_neg hd] at eqn
      refine ⟨by omega,by omega,?_⟩
      intro h2
      have small := count_mono_strict (by decide : 0<1) (one_dvd k) (by omega : 1<k)
      omega
end Granvik

namespace Granvik
open OMA.S_oeis_a277439

private theorem strong_cap {p n : ℕ} (w : Reach p n) (hp : 5 ≤ p)
    (hn : (n:ℤ) ≤ ((p:ℤ)-1)^2) : (w.D:ℤ) < p-1 := by
  have ht : p ≤ w.t := Nat.le_of_dvd w.post w.dv
  have htz : (p:ℤ) ≤ w.t := by exact_mod_cast ht
  have low := w.lower
  have rep := w.repr
  have pos : (0:ℤ) ≤ w.D := by positivity
  by_contra! bad
  nlinarith [mul_nonneg pos (sub_nonneg.mpr htz),
    mul_nonneg (show 0 ≤ (w.D:ℤ)-(p-1) by omega) (show (0:ℤ) ≤ p-1 by omega)]

private theorem displaced_term {p n m i k : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hn : (n:ℤ) ≤ ((p:ℤ)-1)^2) (hi : i ∈ ix n) (hm : 0 < m)
    {s e : ℤ} (hs : s=1 ∨ s= -1) (he : e=1 ∨ e= -1)
    (hcol : (n:ℤ)=m+e) (hroot : (n:ℤ)=3*p*k+2*s) (hv : term p m i ≠ 0) :
    e= -s ∧ i=2 := by
  by_cases hd : i+1 ∣ m
  · rw [term,if_pos hd] at hv
    have lo := (Finset.mem_Icc.mp hi).1
    obtain ⟨h⟩ := support (Nat.div_pos (Nat.le_of_dvd hm hd) (by omega)) hv
    have step : (n:ℤ) = ↑(i+1)*↑(m/(i+1))+e := by
      rw [← Nat.cast_mul,Nat.mul_div_cancel' hd,hcol]
    let w := h.step (n:=n) (d:=i+1) (by omega) he step
    have cap := strong_cap w hp hn
    have div : (p:ℤ) ∣ w.E-2*s := by
      obtain ⟨u,hu⟩ := w.dv
      refine ⟨3*(k:ℤ)-w.D*u,?_⟩
      have eqn := w.repr
      rw [hu,Nat.cast_mul] at eqn
      linear_combination hroot - eqn
    have wa := w.lower
    have wb := w.upper
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by rcases hs with rfl|rfl <;> omega)
    change ↑(i+1)*h.E+e-2*s=0 at hz
    have de : (↑(i+1):ℤ) ∣ 2*s-e := ⟨h.E,by linarith⟩
    rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num at de ⊢
    all_goals first
      | have q : i+1 ∣ 1 := by exact_mod_cast de
        have hle := Nat.le_of_dvd (by decide : 0<1) q
        omega
      | have q : i+1 ∣ 3 := by exact_mod_cast de
        have hq := (Nat.dvd_prime Nat.prime_three).mp q
        omega
  · simp [term,hd] at hv

private theorem displaced_aux {p n k : ℕ} [Fact p.Prime] (hp : 5≤p) (hk : 2≤k)
    (hn : (n:ℤ) ≤ ((p:ℤ)-1)^2) {s : ℤ} (hs : s=1 ∨ s= -1)
    (hr : (n:ℤ) = 3*p*k+2*s) : val p n > padicValNat p n := by
  have hpk : 10 ≤ p*k := by nlinarith [Nat.mul_le_mul hp hk]
  have hpkz : (10:ℤ) ≤ p*k := by exact_mod_cast hpk
  have n3 : 3 ≤ n := by rcases hs with rfl|rfl <;> linarith
  have cap : n+1≤p^2 := by
    have h : (n:ℤ)+1 ≤ (p:ℤ)^2 := by nlinarith
    exact_mod_cast h
  have wrong {m : ℕ} (hm : 0 < m) (eqn : (n:ℤ)=m+s) : column p n m=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hv
    have h := (displaced_term hp hn hi hm hs hs eqn hr hv).1
    rcases hs with rfl|rfl <;> norm_num at h
  have right {m : ℕ} (hm : 0 < m) (eqn : (n:ℤ)=m-s) : column p n m=term p m 2 := by
    apply Finset.sum_eq_single
    · intro i hi hne
      by_contra hv
      have es : -s=1 ∨ -s= -1 := by rcases hs with rfl|rfl <;> norm_num
      exact hne (displaced_term hp hn hi hm hs es (by linarith) hr hv).2
    · exact fun h => (h (Finset.mem_Icc.mpr ⟨by decide,by omega⟩)).elim
  have child {m : ℕ} (eqn : (n:ℤ) = m-s) (hm : m≤n+1) : term p m 2 < 0 := by
    have hm3 : (3:ℤ) ∣ m := ⟨(p:ℤ)*k+s,by linarith⟩
    have hd : 3 ∣ m := by exact_mod_cast hm3
    have hr3 := Nat.mul_div_cancel' hd
    have eqy : (↑(m/3):ℤ)=p*k+s := by
      have hz : (3:ℤ)*↑(m/3)=m := by exact_mod_cast hr3
      linarith
    have bound : m/3+1≤p^2 := by omega
    have hv := (neg (by omega : 3≤p) k (by omega) (m/3) bound s hs eqy).2.2 hk
    simpa [term,hd] using hv
  have v := val_expand (p:=p) (by omega : 2≤n)
  rcases hs with rfl|rfl
  · rw [wrong (m:=n-1) (by omega) (by omega),right (m:=n+1) (by omega) (by omega)] at v
    have h := child (m:=n+1) (by omega) (by omega)
    omega
  · rw [wrong (m:=n+1) (by omega) (by omega),right (m:=n-1) (by omega) (by omega)] at v
    have h := child (m:=n-1) (by omega) (by omega)
    omega

theorem displaced {n p k : ℕ} (hp : p.Prime) (h5 : 5≤p) (hk : 2≤k)
    (hn : (n:ℤ) ≤ ((p:ℤ)-1)^2) {s : ℤ} (hs : s=1 ∨ s= -1)
    (hr : (n:ℤ)=3*p*k+2*s) : padicValRat p (c n/(n:ℚ)) > 0 ∧ c n ≠ (n:ℚ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hv := displaced_aux h5 hk hn hs hr
  have npos : 0<n := by
    have h : 10 ≤ p*k := by nlinarith [Nat.mul_le_mul h5 hk]
    have h' : (10:ℤ) ≤ p*k := by exact_mod_cast h
    rcases hs with rfl|rfl <;> linarith
  constructor
  · rw [padicValRat.div (c_pos npos).ne' (Nat.cast_ne_zero.mpr (by omega)),padicValRat.of_nat]
    exact sub_pos.mpr hv
  · intro bad
    rw [val,bad,padicValRat.of_nat] at hv
    omega

#print axioms displaced
end Granvik
