import OMAStatements.S_oeis_a047837

/-!
STATUS: NEW

# Extending arbitrary long rows in Honaker's triangle

MattGaiser's independently written full proof of Honaker's conjecture is in
https://github.com/lefttosolve2/open-math-agents/pull/74764. It constructs an
explicit long-row partition with a special pool. Here we prove an extension
statement for every prescribed feasible collection of long rows, with no
extra condition on its pool. The growing-row construction in that source
and its numerical certificates are not used in this file.

The Keith–McCranie bound is taken directly from the registered source, OEIS
A047837. For every positive n, completing the rows of sizes strictly above
n/3 at this bound suffices to extend that very filling. The finite n ≤ 8
instances include explicit witnesses. The exact-surplus and positive-surplus
core conditions are also formally equivalent together to the original pointwise
equality. The companion theorems do not claim priority for the original equality.
-/

/-! An exact maximizing index for the Keith–McCranie bound in Honaker's problem. -/

namespace HonakerKeith
open OMA.S_oeis_a047837

private theorem twice_t (a : ℕ) : 2 * t a = a*(a+1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self _))

private theorem rat_t (a : ℕ) : (t a : ℚ) = (a:ℚ)*(a+1)/2 := by
  have H : (2:ℚ) * t a = (a:ℚ)*(a+1) := by exact_mod_cast twice_t a
  linarith

private def weight (n m : ℕ) : ℚ :=
  let u : ℚ := 2*(n:ℚ)+1
  (m*(u-m)^2+2*(u-m))/8

private theorem index_weight (n r : ℕ) (hr : 1≤r) (hrn : r≤n) :
    (t (t n-t (r-1)) : ℚ) / (n-r+1:ℕ) = weight n (n-r+1) := by
  have htr : t (r-1) ≤ t n := by
    unfold t
    gcongr <;> omega
  have hne : ((n-r+1:ℕ):ℚ) ≠ 0 := by positivity
  rw [rat_t, Nat.cast_sub htr, rat_t, rat_t]
  unfold weight
  field_simp [hne]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub hr,Nat.cast_sub hrn]
  ring

private theorem diff (n m : ℕ) :
    8*(weight n (m+1)-weight n m) =
      (2*(n:ℚ)-m)*(2*n-3*m)-m-2 := by
  simp only [weight,Nat.cast_add,Nat.cast_one]
  ring

private theorem up (n m : ℕ) (hm : m<n) (hl : 3*m<2*n) :
    weight n m ≤ weight n (m+1) := by
  have h1 : (1:ℚ) ≤ 2*(n:ℚ)-3*m := by
    have h : 1+3*(m:ℚ) ≤ 2*n := by exact_mod_cast (show 1+3*m ≤ 2*n by omega)
    linarith
  have h2 : (m:ℚ)+2 ≤ 2*n-m := by
    have h : (m:ℚ)+1 ≤ n := by exact_mod_cast (show m+1≤n by omega)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(n:ℚ)-m by linarith [Nat.cast_nonneg (α:=ℚ) m])
  linarith [diff n m]

private theorem down (n m : ℕ) (hm : m≤n) (hl : 2*n≤3*m) :
    weight n (m+1) ≤ weight n m := by
  have h1 : 2*(n:ℚ) ≤ 3*m := by exact_mod_cast hl
  have h2 : (m:ℚ) ≤ n := by exact_mod_cast hm
  have h := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*(n:ℚ)-m)
    (by linarith : 2*(n:ℚ)-3*m ≤ 0)
  linarith [diff n m]

private theorem best (n m : ℕ) (hm : m≤n) : weight n m ≤ weight n (n-n/3) := by
  let b := n-n/3
  change weight n m ≤ weight n b
  by_cases h : m≤b
  · have hup (j : ℕ) (hj : m≤j) (hb : j≤b) : weight n m ≤ weight n j := by
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        apply (ih (by omega)).trans (up n j ?_ ?_) <;> dsimp [b] at hb <;> omega
    exact hup b h le_rfl
  · have hdn (j : ℕ) (hj : b≤j) (hn : j≤n) : weight n j ≤ weight n b := by
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        apply (down n j (by omega) ?_).trans (ih (by omega))
        dsimp [b] at hj
        omega
    exact hdn m (by omega) hm

/-- In Keith's maximum it suffices to use the rows of lengths strictly greater than n/3. -/
theorem exact_max (n : ℕ) (hn : 1≤n) : A047873 n =
    ⌈(t (t n-t (n/3)) : ℚ) / (n-n/3:ℕ)⌉₊ := by
  by_cases h : n=1
  · subst n; norm_num [A047873,t]
  have hr : n/3+1∈Finset.Icc 1 (n-1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hcast : n-(n/3+1)+1=n-n/3 := by omega
  rw [A047873,if_neg h]
  apply le_antisymm
  · apply Finset.sup_le
    intro r hmem
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hmem
    apply Nat.ceil_mono
    rw [index_weight n r h1 (by omega)]
    have e := index_weight n (n/3+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel,hcast] at e
    rw [e]
    exact best n _ (by omega)
  · convert Finset.le_sup (f:=fun r => ⌈(t (t n-t (r-1)) : ℚ) / (n-r+1:ℕ)⌉₊) hr using 1
    simp [hcast]

end HonakerKeith

/-! The Keith–McCranie lower bound for globally distinct positive entries in Honaker's triangle. -/
namespace HonakerLower
open OMA.S_oeis_a047837

private theorem twice (a : ℕ) : 2*t a=a*(a+1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self _))

private theorem t_succ (a : ℕ) : t (a+1)=t a+(a+1) := by
  nlinarith only [twice a,twice (a+1)]

/-- Positive distinct entries of cardinality k have sum at least t(k). -/
theorem triangle_le_sum (v : Finset ℕ) (hp : ∀ i∈v, 0 < i) :
    t v.card ≤ ∑ i ∈ v, i := by
  induction v using Finset.induction_on_max with
  | empty => simp [t]
  | insert a s hl ih =>
    have ha : a∉s := fun ha => (hl a ha).false
    have hp' (i) (hi : i∈s) : 0 < i := hp _ (Finset.mem_insert_of_mem hi)
    have hpos := hp _ (Finset.mem_insert_self _ _)
    have hc := Finset.card_le_card (show s ⊆ Finset.Icc 1 (a-1) by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨hp' i hi,by have := hl i hi; omega⟩)
    rw [Nat.card_Icc] at hc
    rw [Finset.card_insert_of_notMem ha,t_succ,Finset.sum_insert ha]
    have := ih hp'
    omega

private theorem tri_tail (p l : ℕ) : (∑ i : Fin l, (p + i.val + 1)) = t (p+l)-t p := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p+i+1)]
  suffices hh : (∑ i ∈ Finset.range l, (p+i+1)) + t p = t (p+l) by omega
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ,←Nat.add_assoc p l 1,t_succ]; omega

/-- Summing the l longest rows gives the triangular bound before taking a ceiling. -/
theorem long_rows (p l Q : ℕ) (H : IsHonakerSum (p+l) Q) :
    t (t (p+l) - t p) ≤ l*Q := by
  classical
  obtain ⟨e,hpos,hinj,hsum⟩ := H
  let row (i : Fin l) : Fin (p+l) := ⟨p+i.val,by omega⟩
  let f (x : Σ i : Fin l, Fin (p+i.val+1)) := e (row x.1) x.2
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have ht := hinj (a₁:=⟨row i,j⟩) (a₂:=⟨row i',j'⟩) he
    have hfirst := congrArg (fun z : Σ i : Fin (p+l), Fin (i.val+1) => z.1.val) ht
    change p+i.val=p+i'.val at hfirst
    have h : i=i' := Fin.ext (by omega)
    subst i'
    have h := Sigma.mk.inj ht
    obtain rfl : j=j' := eq_of_heq h.2
    rfl
  have bound := triangle_le_sum (Finset.univ.image f) (by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact hpos _ _)
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_sigma] at bound
  simp only [Fintype.card_fin] at bound
  rw [tri_tail, Finset.sum_image hf.injOn] at bound
  have hsum' : ∑ x, f x = l*Q := by
    rw [Fintype.sum_sigma]
    change (∑ i : Fin l, ∑ j, e (row i) j) = _
    simp [hsum]
  simpa [hsum'] using bound

/-- Every feasible sum is at least Keith's bound. -/
theorem lower_for_sum (n Q : ℕ) (H : IsHonakerSum n Q) : A047873 n ≤ Q := by
  by_cases h : n=1
  · subst n
    have hs := long_rows 0 1 Q H
    simpa [A047873,t] using hs
  rw [A047873,if_neg h]
  apply Finset.sup_le
  intro r hr
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hr
  have heq : (r-1)+(n-r+1)=n := by omega
  have hb := long_rows (r-1) (n-r+1) Q (heq.symm ▸ H)
  rw [heq] at hb
  rw [Nat.ceil_le,div_le_iff₀ (by positivity)]
  exact_mod_cast (by simpa [Nat.mul_comm] using hb :
    t (t n-t (r-1)) ≤ Q*(n-r+1))

/-- An explicit nonoptimal feasible sum, so that taking the natural infimum loses no witness. -/
theorem feasible (n : ℕ) : ∃ Q, IsHonakerSum n Q := by
  let B := n+1
  let w (i : ℕ) := i*(i*B) + t i
  have hw : StrictMono w := by
    apply strictMono_nat_of_lt_succ
    intro i
    dsimp [w]
    rw [t_succ]
    nlinarith only [Nat.zero_le (i*B),Nat.zero_le B,Nat.zero_le i]
  let Q := w n + (n+1)*B+1
  let e (i : Fin n) (j : Fin (i.val+1)) :=
    if j.val=0 then Q-w i.val else i.val*B+j.val
  have big (i : Fin n) : (n+1)*B < Q-w i.val := by
    have := hw.monotone i.isLt.le
    dsimp only [Q]
    omega
  have small (i : Fin n) (j : Fin (i.val+1)) : i.val*B+j.val ≤ (n+1)*B := by
    have h := Nat.mul_le_mul_right B (show i.val+1≤n+1 by omega)
    rw [Nat.add_mul,one_mul] at h
    dsimp [B] at *
    omega
  refine ⟨Q,e,?_,?_,?_⟩
  · intro i j
    dsimp [e]
    split
    · exact (Nat.zero_le _).trans_lt (big _)
    · omega
  · rintro ⟨i,j⟩ ⟨i',j'⟩ he
    change e i j=e i' j' at he
    dsimp [e] at he
    split at he <;> rename_i hj
    · split at he <;> rename_i hj'
      · have h₁ := big i
        have h₂ := big i'
        have hi : i=i' := Fin.ext (hw.injective (by omega))
        subst i'
        obtain rfl : j=j' := Fin.ext (by omega)
        rfl
      · have := big i
        have := small i' j'
        omega
    · split at he <;> rename_i hj'
      · have := big i'
        have := small i j
        omega
      · have hlt (a b : Fin n) (j : Fin (a.val+1)) (hab : a<b) :
            a.val*B+j.val < b.val*B := by
          have h := Nat.mul_le_mul_right B (show a.val+1≤b.val by exact hab)
          rw [Nat.add_mul,one_mul] at h
          have hjB : j.val < B := by dsimp [B]; omega
          omega
        have hi : i=i' := by
          rcases lt_trichotomy i i' with hl|hl|hl
          · have := hlt _ _ j hl; omega
          · exact hl
          · have := hlt _ _ j' hl; omega
        subst i'
        obtain rfl : j=j' := Fin.ext (by omega)
        rfl
  · intro i
    rw [Fin.sum_univ_succ]
    change (Q-w i.val) + (∑ j : Fin i.val, (i.val*B+(j.val+1))) = Q
    rw [Finset.sum_add_distrib]
    have ht := tri_tail 0 i.val
    simp [t] at ht
    have sumj : (∑ j : Fin i.val, (j.val+1)) = t i.val := by simpa [t] using ht
    rw [sumj]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    have := big i
    dsimp [w] at *
    omega

theorem attained (n : ℕ) : IsHonakerSum n (a n) :=
  Nat.sInf_mem (s:={Q : ℕ | IsHonakerSum n Q}) (feasible n)

theorem lower_for_minimum (n : ℕ) : A047873 n ≤ a n :=
  lower_for_sum n _ (attained n)

end HonakerLower

namespace HonakerExtension

private theorem free_pair (U : Finset ℕ) (P d B : ℕ)
    (hb : (U.filter (P < ·)).card  ≤  B) (hd : 2*P+2*B+3  ≤  d) :
    ∃ a b : ℕ, P<a ∧ a<b ∧ a+b=d ∧ a∉U ∧ b∉U := by
  classical
  by_contra! h
  let choices := Finset.Icc 1 (B+1)
  let f := fun v : ℕ => if P+v∈U then P+v else d-(P+v)
  have blocked {v} (hv : v ∈ choices) : f v ∈ U ∧ P < f v := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hv
    dsimp [f]
    split_ifs with ha
    · exact ⟨ha,by omega⟩
    · have hh := h (P+v) (d-(P+v)) (by omega) (by omega) (by omega) ha
      exact ⟨hh,by omega⟩
  have inj : Set.InjOn f (choices : Set ℕ) := by
    intro v hv w hw h
    obtain ⟨vl,vh⟩ := Finset.mem_Icc.mp hv
    obtain ⟨wl,wh⟩ := Finset.mem_Icc.mp hw
    dsimp [f] at h
    split_ifs at h <;> omega
  have hc := Finset.card_le_card_of_injOn (s:=choices) (t:=U.filter (P < ·)) f
    (fun v hv => Finset.mem_filter.mpr (blocked hv)) inj
  simp [choices,Nat.card_Icc] at hc
  omega

/-- Complete one short row with at most two entries above its counting threshold. -/
theorem choose_row (U : Finset ℕ) (i P B Q : ℕ) (hi : 2 ≤ i)
    (hc : U.card+i ≤ P) (hb : (U.filter (P < ·)).card  ≤  B)
    (hq : (i-2)*(P-2)+2*P+2*B+3  ≤  Q) :
    ∃ R : Finset ℕ, R.card=i ∧ Disjoint R U ∧ (∀ x∈R, 0<x) ∧
      (∑ x∈R, x) = Q ∧ (R.filter (P < ·)).card ≤ 2 := by
  classical
  let S := Finset.Icc 1 (P-2) \ U
  have hcount := Finset.card_le_card_sdiff_add_card (s:=Finset.Icc 1 (P-2)) (t:=U)
  have hs : i-2 ≤ S.card := by
    dsimp [S]
    simp [Nat.card_Icc] at hcount
    omega
  obtain ⟨T,hT,cardT⟩ := Finset.exists_subset_card_eq hs
  have spec {v} (hv : v∈T) : (1 ≤ v ∧ v ≤ P-2) ∧ v∉U := by
    simpa [S,Finset.mem_Icc] using hT hv
  let w := ∑ x∈T,x
  have hw : w  ≤  (i-2)*(P-2) := by
    simpa [w,cardT] using (Finset.sum_le_card_nsmul T id (P-2) (fun x hx => (spec hx).1.2))
  obtain ⟨a,b,ha,hab,hsum,hau,hbu⟩ := free_pair U P (Q-w) B hb (by omega)
  have hat : a∉T := fun h => by have := (spec h).1.2; omega
  have hbt : b∉T := fun h => by have := (spec h).1.2; omega
  have hne : a ≠ b := hab.ne
  refine ⟨insert a (insert b T),?_,?_,?_,?_,?_⟩
  · simp [hne,hat,hbt,cardT]; omega
  · apply Finset.disjoint_left.mpr
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl|rfl|h
    · exact hau
    · exact hbu
    · exact (spec h).2
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl|rfl|h
    · omega
    · omega
    · exact (spec h).1.1
  · simp [hne,hat,hbt]
    change a + (b+w) = Q
    omega
  · have empty : T.filter (P < ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx
      have := (spec hx).1.2
      omega
    simp [Finset.filter_insert,ha,show P<b by omega,empty,hne]

end HonakerExtension

namespace HonakerExtension
open OMA.S_oeis_a047837

private theorem twice_t (n : ℕ) : 2*t n = n*(n+1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self _))

private theorem t_mono {i n : ℕ} (h : i ≤ n) : t i ≤ t n := by
  unfold t
  gcongr

theorem ceiling_window (n : ℕ) (hn : 1 ≤ n) :
    let m := n-n/3
    let N := t n-t (n/3)
    t N ≤ m*A047873 n ∧ m*A047873 n < t N + m := by
  dsimp only
  rw [HonakerKeith.exact_max n hn]
  let m := n-n/3
  let w := t (t n-t (n/3))
  have hm : (0:ℚ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have lo := (div_le_iff₀ hm).mp (Nat.le_ceil ((w:ℚ)/m))
  have hi := Nat.ceil_lt_add_one (show (0:ℚ) ≤ w/m by positivity)
  have hc := mul_lt_mul_of_pos_right hi hm
  rw [add_mul,div_mul_cancel₀ _ hm.ne',one_mul] at hc
  constructor
  · exact_mod_cast (by simpa [mul_comm] using lo : (w:ℚ) ≤ m * (⌈(w:ℚ)/m⌉₊:ℕ))
  · exact_mod_cast (by simpa [mul_comm] using hc : (m:ℚ) * (⌈(w:ℚ)/m⌉₊:ℕ) < w + m)

private theorem objective (n : ℕ) (hn : 1 ≤ n) (s : ℕ) (hs : s=n/3) :
    ((n:ℚ)-s)*(n+s+1)^2 + 2*(n+s+1) ≤ 8*A047873 n := by
  have hs' : s ≤ n := by omega
  let N := t n - t s
  have hN : 2*(N:ℚ) = ((n:ℚ)-s)*(n+s+1) := by
    simp only [N,Nat.cast_sub (t_mono hs')]
    have h1 : 2*(t n:ℚ) = n*(n+1) := by exact_mod_cast twice_t n
    have h2 : 2*(t s:ℚ) = s*(s+1) := by exact_mod_cast twice_t s
    linarith
  have hc := (ceiling_window n hn).1
  rw [←hs] at hc
  have hc' : (t N:ℚ) ≤ ((n-s:ℕ):ℚ)*A047873 n := by exact_mod_cast hc
  rw [Nat.cast_sub hs'] at hc'
  have hprod : 2*(t N:ℚ) = N*(N+1) := by exact_mod_cast twice_t N
  have hpos : 0 < (n:ℚ)-s := by exact sub_pos.mpr (by exact_mod_cast (show s<n by omega))
  apply le_of_mul_le_mul_left (a:=(n:ℚ)-s) (by
    calc
      _ = 4 * (N:ℚ)*((N:ℚ)+1) := by linear_combination (2*(N:ℚ) + ((n:ℚ)-s)*(n+s+1) + 2) * -hN
      _ ≤ _ := by nlinarith only [hc',hprod]) hpos

private theorem nonneg_slack (i k r : ℚ) (hi : 0 ≤ i) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (bound : 1 ≤ i ∨ 1 ≤ k) :
    let v := i+2
    let s := v+k
    let n := 3*s+r
    let P := (n*(n+1)-(v-1)*v)/2
    0 ≤ (n-s)*(n+s+1)^2+2*(n+s+1) - 8*((v-2)*(P-2)+2*P+2*(1+2*k)+3) := by
  rcases bound with bi|bk
  · obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le bi
    dsimp only
    ring_nf
    positivity
  · obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le bk
    dsimp only
    ring_nf
    positivity

theorem slack (n i : ℕ) (hn : 9 ≤ n) (hi : 2 ≤ i) (his : i ≤ n/3) :
    let P := t n - t (i-1)
    (i-2)*(P-2)+2*P+2*(1+2*(n/3-i))+3 ≤ A047873 n := by
  dsimp only
  let s := n/3
  have his' : i ≤ s := his
  have hip : i-1 ≤ n := by omega
  have hP : 2*((t n:ℚ)-t (i-1)) = (n:ℚ)*(n+1)-(i-1)*i := by
    have h1 : 2*(t n:ℚ) = n*(n+1) := by exact_mod_cast twice_t n
    have h2 : 2*(t (i-1):ℚ) = ((i-1:ℕ):ℚ)*(((i-1:ℕ):ℚ)+1) := by exact_mod_cast twice_t (i-1)
    rw [Nat.cast_sub (by omega : 1 ≤ i)] at h2
    push_cast at h2
    linarith
  have hPn : 2 ≤ t n - t (i-1) := by
    have q := twice_t n
    have p := twice_t (i-1)
    have : i-1+2 ≤ n := by omega
    have mul := Nat.mul_le_mul this (show i-1+2+1 ≤ n+1 by omega)
    have hh : 2*t (i-1)+4 ≤ 2*t n := by
      rw [q,p]
      apply le_trans _ mul
      generalize i-1 = k
      nlinarith
    omega
  have ht := objective n (by omega) s rfl
  have bound : 1 ≤ ((i:ℚ)-2) ∨ 1 ≤ (s:ℚ)-i := by
    by_cases h3 : 3 ≤ i
    · left; linarith [show (3:ℚ) ≤ i by exact_mod_cast h3]
    · right; have : i+1 ≤ s := by dsimp [s]; omega
      linarith [show (i:ℚ)+1 ≤ s by exact_mod_cast this]
  have heq : 3*(s:ℚ)+ ((n%3:ℕ):ℚ) = n := by exact_mod_cast Nat.div_add_mod n 3
  have sk := nonneg_slack ((i:ℚ)-2) ((s:ℚ)-i) (↑(n%3):ℚ)
    (by linarith [show (2:ℚ) ≤ i by exact_mod_cast hi])
    (sub_nonneg.mpr (by exact_mod_cast his')) (by positivity) bound
  dsimp only at sk
  rw [sub_add_cancel,add_sub_cancel,heq] at sk
  have hsP : ((n:ℚ)*(n+1)-(i-1)*i)/2 = (t n:ℚ)-t (i-1) := by linarith
  rw [hsP] at sk
  qify [hi,hPn,t_mono hip,his]
  exact (by linarith only [sk,ht] :
    ((i:ℚ)-2)*((t n:ℚ)-t (i-1)-2)+2*((t n:ℚ)-t (i-1))+2*(1+2*((s:ℚ)-i))+3 ≤ A047873 n)

/-- Two entries strictly beyond N+s already exceed the long rows' total surplus. -/
theorem outlier (U : Finset ℕ) (N m s Q : ℕ) (hcard : U.card = N)
    (hpos : ∀ x∈U, 0 < x) (hsum : (∑ x∈U, x) = m*Q)
    (hex : m*Q < t N+m) (hm : m ≤ 2*s+2) :
    (U.filter (N+s < ·)).card ≤ 1 := by
  classical
  by_contra! bad
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp bad
  obtain ⟨hau,hal⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbu,hbl⟩ := Finset.mem_filter.mp hb
  have hb' : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm,hbu⟩
  let V := (U.erase a).erase b
  have base := HonakerLower.triangle_le_sum V (fun x hx =>
    hpos x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
  have total := U.sum_erase_add id hau
  have total' := (U.erase a).sum_erase_add id hb'
  simp only [id_eq] at total total'
  have cardV : V.card = N-2 := by
    simp only [V,Finset.card_erase_of_mem hb',Finset.card_erase_of_mem hau,hcard]
    omega
  have hn : 2 ≤ N := by
    have := Finset.card_filter_le U (N+s < ·)
    omega
  have ht : t (N-2)+2*N = t N+1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk]
    rw [show 2+k-2=k by omega]
    nlinarith only [twice_t k,twice_t (2+k)]
  rw [cardV] at base
  dsimp [V] at base
  omega

end HonakerExtension

namespace HonakerExtension
open OMA.S_oeis_a047837

structure Family (n Q k : ℕ) (F : ℕ → Finset ℕ) : Prop where
  size : ∀ i ∈ Finset.Ioc k n, (F i).card=i
  total : ∀ i ∈ Finset.Ioc k n, (∑ x∈F i,x)=Q
  positive : ∀ i ∈ Finset.Ioc k n, ∀ x∈F i, 0 < x
  apart : (↑(Finset.Ioc k n) : Set ℕ).PairwiseDisjoint F

def used (n k : ℕ) (F : ℕ → Finset ℕ) := (Finset.Ioc k n).biUnion F

theorem tri_succ (k : ℕ) : t (k+1)=t k+(k+1) := by
  have h (i : ℕ) : 2*t i=i*(i+1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self _))
  nlinarith only [h k,h (k+1)]

theorem tri_mono : Monotone t := by
  apply monotone_nat_of_le_succ
  intro k
  rw [tri_succ]; omega

private theorem card_used {n Q k F} (H : Family n Q k F) (hk : k ≤ n) :
    (used n k F).card = t n-t k := by
  rw [used,Finset.card_biUnion H.apart,Finset.sum_congr rfl H.size]
  clear H F Q
  induction n,hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn,tri_succ,ih]
    have := tri_mono hn
    omega

theorem info {n Q k F} (H : Family n Q k F) (hk : k ≤ n) :
    (used n k F).card=t n-t k ∧
    (∀ x∈used n k F, 0 < x) ∧ (∑ x∈used n k F,x)=(n-k)*Q := by
  refine ⟨card_used H hk,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,v⟩ := Finset.mem_biUnion.mp hx
    exact H.positive i hi x v
  · rw [used,Finset.sum_biUnion H.apart,Finset.sum_congr rfl H.total]
    simp [Nat.card_Ioc]

theorem add_row {n Q k F} (H : Family n Q (k+1) F) (hk : k+1 ≤ n)
    (R : Finset ℕ) (hc : R.card=k+1) (hd : Disjoint R (used n (k+1) F))
    (hp : ∀ x∈R, 0 < x) (hw : (∑ x∈R,x)=Q) :
    ∃ G, Family n Q k G ∧ used n k G=R ∪ used n (k+1) F ∧
      ∀ i, k+1 < i → G i=F i := by
  classical
  let G := fun i => if i=k+1 then R else F i
  have old {i} (hi : i∈Finset.Ioc k n) (hne : i≠k+1) : i∈Finset.Ioc (k+1) n := by
    simp [Finset.mem_Ioc] at *; omega
  have hdis := (Finset.disjoint_biUnion_right R (Finset.Ioc (k+1) n) F).mp hd
  refine ⟨G,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    by_cases h : i=k+1
    · simpa [G,h] using hc
    · simpa [G,h] using H.size i (old hi h)
  · intro i hi
    by_cases h : i=k+1
    · simpa [G,h] using hw
    · simpa [G,h] using H.total i (old hi h)
  · intro i hi
    by_cases h : i=k+1
    · simpa [G,h] using hp
    · simpa [G,h] using H.positive i (old hi h)
  · intro i hi j hj hij
    change Disjoint (G i) (G j)
    by_cases h : i=k+1 <;> by_cases h' : j=k+1
    · exact False.elim (hij (h.trans h'.symm))
    · simpa [G,h,h'] using hdis j (old hj h')
    · simpa [G,h,h'] using (hdis i (old hi h)).symm
    · simpa [G,h,h',Function.onFun] using H.apart (old hi h) (old hj h') hij
  · ext x
    simp only [used,Finset.mem_biUnion,Finset.mem_union]
    constructor
    · rintro ⟨i,hi,hx⟩
      by_cases h : i=k+1
      · exact Or.inl (by simpa [G,h] using hx)
      · exact Or.inr ⟨i,old hi h,by simpa [G,h] using hx⟩
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨k+1,Finset.mem_Ioc.mpr ⟨by omega,hk⟩,by simpa [G] using h⟩
      · have hi' := Finset.mem_Ioc.mp hi
        exact ⟨i,Finset.mem_Ioc.mpr ⟨by omega,hi'.2⟩,by simpa [G,show i≠k+1 by omega] using h⟩
  · intro i hi
    simp [G,show i≠k+1 by omega]

theorem finish_one {n Q F} (H : Family n Q 1 F) (hn : 2 ≤ n) :
    ∃ G, Family n Q 0 G ∧ ∀ i, 1 < i → G i=F i := by
  have hlt {i x} (hi : i∈Finset.Ioc 1 n) (hx : x∈F i) : x < Q := by
    have hs := H.size i hi
    obtain ⟨y,hy,hyx⟩ := (F i).exists_mem_ne (by have := Finset.mem_Ioc.mp hi; omega) x
    have hsum := Finset.sum_erase_add (F i) id hx
    have hle := Finset.single_le_sum (f:=id) (fun z _ => Nat.zero_le z) (Finset.mem_erase.mpr ⟨hyx,hy⟩)
    have hpos := H.positive i hi y hy
    have hw := H.total i hi
    simp only [id_eq] at *
    omega
  have h2 : 2∈Finset.Ioc 1 n := Finset.mem_Ioc.mpr ⟨by decide,hn⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by rw [H.size 2 h2]; decide)
  have hQ := hlt h2 hz
  obtain ⟨G,hG,_,ha⟩ := add_row H (by omega) {Q} (by simp) (by
    simp only [Finset.disjoint_singleton_left,used,Finset.mem_biUnion]
    rintro ⟨i,hi,h⟩; exact (hlt hi h).false) (by simpa using (show 0 < Q by omega)) (by simp)
  exact ⟨G,hG,ha⟩

theorem fill_rows {n Q s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (F : ℕ → Finset ℕ) (H : Family n Q s F)
    (slack : ∀ i, 2 ≤ i → i ≤ s → (i-2)*(t n-t (i-1)-2)+2*(t n-t (i-1))+2*(1+2*(s-i))+3 ≤ Q)
    (outliers : ((used n s F).filter (t n-t (s-1) < ·)).card ≤ 1) :
    ∃ G, Family n Q 0 G ∧ ∀ i, s < i → G i=F i := by
  have aux (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ s) (A : ℕ → Finset ℕ) (HA : Family n Q k A)
      (hb : ((used n k A).filter (t n-t (k-1) < ·)).card ≤ 1+2*(s-k)) :
      ∃ G, Family n Q 0 G ∧ ∀ i, k < i → G i=A i := by
    induction k,hk using Nat.le_induction generalizing A with
    | base => exact finish_one HA (by omega)
    | succ k hk ih =>
      let P := t n-t k
      have ht := tri_succ k
      have hle := tri_mono (show k+1 ≤ n by omega)
      obtain ⟨R,hc,hd,hp,hw,hh⟩ := choose_row (used n (k+1) A) (k+1) P (1+2*(s-(k+1))) Q (by omega)
        (by rw [card_used HA (by omega)]; dsimp [P]; omega)
        (by simpa [P] using hb) (by simpa [P] using slack (k+1) (by omega) hk')
      obtain ⟨B,hB,hu,hAB⟩ := add_row HA (by omega) R hc hd hp hw
      have mono_filter (V : Finset ℕ) :
          (V.filter (t n-t (k-1) < ·)).card ≤ (V.filter (P < ·)).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
        have := tri_mono (show k-1 ≤ k by omega)
        exact Finset.mem_filter.mpr ⟨hz,by dsimp [P]; omega⟩
      obtain ⟨G,hG,hBG⟩ := ih (by omega) B hB (by
        rw [hu,Finset.filter_union]
        apply (Finset.card_union_le _ _).trans
        have hA := (mono_filter (used n (k+1) A)).trans (show ((used n (k+1) A).filter (P < ·)).card ≤ _ by simpa [P] using hb)
        have hR := (mono_filter R).trans hh
        omega)
      exact ⟨G,hG,fun i hi => (hBG i (by omega)).trans (hAB i hi)⟩
  exact aux s (by omega) le_rfl F H (by simpa using outliers)

theorem to_source {n Q F} (H : Family n Q 0 F) : IsHonakerSum n Q := by
  classical
  have hi (i : Fin n) : i.val+1∈Finset.Ioc 0 n := Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
  let e (i : Fin n) := ((F (i.val+1)).orderIsoOfFin (H.size _ (hi i))).toEquiv
  refine ⟨fun i j => (e i j).val,fun i j => H.positive _ (hi i) _ (e i j).property,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    by_cases he : i=i'
    · subst i'
      have h' : j=j' := (e i).injective (Subtype.ext h)
      subst j'; rfl
    · have hd := Finset.disjoint_left.mp (H.apart (hi i) (hi i') (by
        intro heq; exact he (Fin.ext (by omega))))
      exact False.elim (hd (e i j).property (by rw [show ((e i) j).val = ((e i') j').val from h]; exact (e i' j').property))
  · intro i
    exact ((e i).sum_comp Subtype.val).trans ((Finset.sum_coe_sort _ _).trans (H.total _ (hi i)))

end HonakerExtension

namespace HonakerExtension
open OMA.S_oeis_a047837
private theorem sm1 : IsHonakerSum 1 (A047873 1) := by
  rw [HonakerKeith.exact_max _ (by decide)]
  norm_num [t]
  let rows : List (List ℕ) := [[1]]
  refine ⟨fun i j => (rows[i.val]!).getD j.val 0, ?_, ?_, ?_⟩ <;> decide +kernel
private theorem sm2 : IsHonakerSum 2 (A047873 2) := by
  rw [HonakerKeith.exact_max _ (by decide)]
  norm_num [t]
  change IsHonakerSum 2 3
  let rows : List (List ℕ) := [[3], [1, 2]]
  refine ⟨fun i j => (rows[i.val]!).getD j.val 0, ?_, ?_, ?_⟩ <;> decide +kernel
private theorem sm3 : IsHonakerSum 3 (A047873 3) := by
  rw [HonakerKeith.exact_max _ (by decide)]
  norm_num [t]
  let rows : List (List ℕ) := [[8], [6, 2], [1, 3, 4]]
  refine ⟨fun i j => (rows[i.val]!).getD j.val 0, ?_, ?_, ?_⟩ <;> decide +kernel
private theorem sm4 : IsHonakerSum 4 (A047873 4) := by
  rw [HonakerKeith.exact_max _ (by decide)]
  norm_num [t]
  change IsHonakerSum 4 15
  let rows : List (List ℕ) := [[15], [9, 6], [8, 5, 2], [1, 3, 4, 7]]
  refine ⟨fun i j => (rows[i.val]!).getD j.val 0, ?_, ?_, ?_⟩ <;> decide +kernel
private theorem sm5 : IsHonakerSum 5 (A047873 5) := by
  rw [HonakerKeith.exact_max _ (by decide)]
  norm_num [t]
  let rows : List (List ℕ) := [[27], [17, 10], [13, 12, 2], [11, 9, 6, 1], [3, 4, 5, 7, 8]]
  refine ⟨fun i j => (rows[i.val]!).getD j.val 0, ?_, ?_, ?_⟩ <;> decide +kernel
private theorem sm6 : IsHonakerSum 6 (A047873 6) := by
  rw [HonakerKeith.exact_max _ (by decide)]
  norm_num [t]
  let rows : List (List ℕ) := [[43], [18, 25], [19, 17, 7], [16, 15, 11, 1], [14, 13, 10, 4, 2], [3, 5, 6, 8, 9, 12]]
  refine ⟨fun i j => (rows[i.val]!).getD j.val 0, ?_, ?_, ?_⟩ <;> decide +kernel
private theorem sm7 : IsHonakerSum 7 (A047873 7) := by
  rw [HonakerKeith.exact_max _ (by decide)]
  norm_num [t]
  change IsHonakerSum 7 65
  let rows : List (List ℕ) := [[65], [26, 39], [25, 24, 16], [23, 22, 19, 1], [21, 20, 18, 4, 2], [17, 15, 14, 11, 5, 3], [6, 7, 8, 9, 10, 12, 13]]
  refine ⟨fun i j => (rows[i.val]!).getD j.val 0, ?_, ?_, ?_⟩ <;> decide +kernel
private theorem sm8 : IsHonakerSum 8 (A047873 8) := by
  rw [HonakerKeith.exact_max _ (by decide)]
  norm_num [t]
  let rows : List (List ℕ) := [[94], [33, 61], [36, 32, 26], [31, 30, 29, 4], [28, 27, 25, 13, 1], [24, 23, 22, 20, 3, 2], [21, 19, 18, 17, 8, 6, 5], [7, 9, 10, 11, 12, 14, 15, 16]]
  refine ⟨fun i j => (rows[i.val]!).getD j.val 0, ?_, ?_, ?_⟩ <;> decide +kernel
theorem small (n : ℕ) (hn : 1≤n) (h₈ : n≤8) : IsHonakerSum n (A047873 n) := by
  interval_cases n <;> first | exact sm1 | exact sm2 | exact sm3 | exact sm4 | exact sm5 | exact sm6 | exact sm7 | exact sm8
end HonakerExtension

namespace HonakerExtension
open OMA.S_oeis_a047837

/-- Preserve every supplied long row while adding the missing short rows. -/
theorem complete_large (n : ℕ) (hn : 9 ≤ n) (F : ℕ → Finset ℕ)
    (H : Family n (A047873 n) (n/3) F) :
    ∃ G, Family n (A047873 n) 0 G ∧ ∀ i, n/3 < i → G i=F i := by
  let s := n/3
  have hs : s ≤ n := by dsimp [s]; omega
  obtain ⟨hc,hp,hw⟩ := info H hs
  have ho := outlier _ (t n-t s) (n-s) s (A047873 n) hc hp hw
    (ceiling_window n (by omega)).2 (by dsimp [s]; omega)
  have ht : t (s-1)+s=t s := by
    obtain ⟨i,hi⟩ : ∃ j, s=j+1 := ⟨s-1,by dsimp [s]; omega⟩
    rw [hi,Nat.add_sub_cancel,tri_succ]
  have hmono := tri_mono hs
  have heq : t n-t (s-1) = t n-t s+s := by omega
  exact fill_rows (by dsimp [s]; omega) hs F H (fun _ hi hs' => slack n _ hn hi hs')
    (by simpa only [heq] using ho)

end HonakerExtension

namespace OMA.R_oeis_a047837_R1
open OMA.S_oeis_a047837 HonakerExtension

/-- When the long-row total has zero excess, partition exactly the initial interval
into the prescribed row sizes and equal sums. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n →
  let s := n/3
  let N := t n-t s
  let I := Finset.Ioc s n
  (n-s)*A047873 n=t N → ∃ F : ℕ → Finset ℕ,
    (∀ i ∈ I, (F i).card=i ∧ (∑ x∈F i,x)=A047873 n) ∧
    (↑I : Set ℕ).PairwiseDisjoint F ∧ I.biUnion F=Finset.Icc 1 N

/-- At positive excess the long rows may use labels beyond the initial interval,
up to its endpoint plus the total excess. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n →
  let s := n/3
  let N := t n-t s
  let I := Finset.Ioc s n
  let D := (n-s)*A047873 n-t N
  0 < D → ∃ F : ℕ → Finset ℕ,
    (∀ i ∈ I, (F i).card=i ∧ (∑ x∈F i,x)=A047873 n ∧ F i ⊆ Finset.Icc 1 (N+D)) ∧
    (↑I : Set ℕ).PairwiseDisjoint F

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047837.main := by
  intro h1 h2 n hn
  apply le_antisymm _ (HonakerLower.lower_for_minimum n)
  apply Nat.sInf_le (s:={Q : ℕ | IsHonakerSum n Q})
  change IsHonakerSum n (A047873 n)
  by_cases hsmall : n≤8
  · exact small n hn hsmall
  have hn' : 9≤n := by omega
  suffices core : ∃ F, Family n (A047873 n) (n/3) F by
    obtain ⟨F,hF⟩ := core
    obtain ⟨G,hG,_⟩ := complete_large n hn' F hF
    exact to_source hG
  by_cases he : (n-n/3)*A047873 n=t (t n-t (n/3))
  · obtain ⟨F,hF,apart,cover⟩ := h1 n hn' he
    refine ⟨F,fun i hi => (hF i hi).1,fun i hi => (hF i hi).2,?_,apart⟩
    intro i hi x hx
    have hm := Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
    rw [cover] at hm
    exact (Finset.mem_Icc.mp hm).1
  · have hb := (ceiling_window n hn).1
    obtain ⟨F,hF,apart⟩ := h2 n hn' (by omega)
    exact ⟨F,fun i hi => (hF i hi).1,fun i hi => (hF i hi).2.1,
      fun i hi x hx => (Finset.mem_Icc.mp ((hF i hi).2.2 hx)).1,apart⟩

end OMA.R_oeis_a047837_R1

namespace HonakerExtension
open OMA.S_oeis_a047837

private theorem choose_family {n Q s : ℕ} (h : IsHonakerSum n Q) : ∃ F, Family n Q s F := by
  classical
  obtain ⟨e,hp,hi,hw⟩ := h
  let f (i : ℕ) : Finset ℕ :=
    if h : 0 < i ∧ i ≤ n then Finset.univ.image (e ⟨i-1,by omega⟩) else ∅
  have desc {i : ℕ} (h : i∈Finset.Ioc s n) :
      f i=Finset.univ.image (e ⟨i-1,by have := Finset.mem_Ioc.mp h; omega⟩) := by
    have hi := Finset.mem_Ioc.mp h
    simp [f,show 0 < i ∧ i≤n by omega]
  have inj (i : Fin n) : Function.Injective (e i) := by
    intro j k heq
    have hs := hi (a₁:=⟨i,j⟩) (a₂:=⟨i,k⟩) heq
    exact eq_of_heq (Sigma.mk.inj hs).2
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i him
    rw [desc him,Finset.card_image_of_injective _ (inj _)]
    simp
    have := Finset.mem_Ioc.mp him
    omega
  · intro i him
    rw [desc him,Finset.sum_image (inj _).injOn]
    exact hw _
  · intro i him x hx
    rw [desc him] at hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hp _ j
  · intro i him j hjm hne
    change Disjoint (f i) (f j)
    rw [desc him,desc hjm]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp hy
    have hI := Finset.mem_Ioc.mp him
    have hJ := Finset.mem_Ioc.mp hjm
    have hsame := hi (a₁:=⟨⟨j-1,by omega⟩,v⟩) (a₂:=⟨⟨i-1,by omega⟩,u⟩) he
    have hval := congrArg (fun x : Σ a : Fin n, Fin (a.val+1) => x.fst.val) hsame
    change j-1=i-1 at hval
    omega

theorem label_le {U : Finset ℕ} {N T : ℕ} (hc : U.card=N) (hu : ∀ x∈U, 0 < x)
    (hs : (∑ x∈U,x)=T) {x : ℕ} (hx : x∈U) : x ≤ N+(T-t N) := by
  have hpos : 0<N := by rw [←hc]; exact Finset.card_pos.mpr ⟨x,hx⟩
  have h := HonakerLower.triangle_le_sum (U.erase x) (fun z hz => hu z (Finset.mem_of_mem_erase hz))
  rw [Finset.card_erase_of_mem hx,hc] at h
  have hT := HonakerLower.triangle_le_sum U hu
  have hr := Finset.sum_erase_add U id hx
  simp only [id_eq] at hr
  have htri := tri_succ (N-1)
  rw [show N-1+1=N by omega] at htri
  omega

theorem necessary (source : type_of% @OMA.S_oeis_a047837.main) :
    OMA.R_oeis_a047837_R1.H1 ∧ OMA.R_oeis_a047837_R1.H2 := by
  have forms (n : ℕ) (hn : 9≤n) : ∃ F, Family n (A047873 n) (n/3) F := by
    rw [←source n (by omega)]
    exact choose_family (HonakerLower.attained n)
  constructor
  · dsimp only [OMA.R_oeis_a047837_R1.H1]; intro n hn he
    obtain ⟨F,hF⟩ := forms n hn
    obtain ⟨hc,hp,hw⟩ := info hF (by omega)
    refine ⟨F,(fun i hi => ⟨hF.size i hi,hF.total i hi⟩),hF.apart,?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      apply Finset.mem_Icc.mpr
      have b := label_le hc hp hw hx
      exact ⟨hp x hx,by omega⟩
    · simp only [Nat.card_Icc, Nat.add_sub_cancel]; change t n - t (n/3) ≤ (used n (n/3) F).card
      omega
  · dsimp only [OMA.R_oeis_a047837_R1.H2]; intro n hn hD
    obtain ⟨F,hF⟩ := forms n hn
    obtain ⟨hc,hp,hw⟩ := info hF (by omega)
    refine ⟨F,?_,hF.apart⟩
    intro i hi
    refine ⟨hF.size i hi,hF.total i hi,?_⟩
    intro x hx
    have hu : x∈used n (n/3) F := Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
    exact Finset.mem_Icc.mpr ⟨hp x hu,label_le hc hp hw hu⟩
end HonakerExtension

namespace HonakerExtension
open OMA.S_oeis_a047837

private theorem last_pair {n Q F} (H : Family n Q 2 F) (hn : 2≤n)
    (u v : ℕ) (hu : 0 < u) (huv : u<v) (hs : u+v=Q)
    (hcap : t n-t 2+((n-2)*Q-t (t n-t 2)) < u) :
    ∃ G, Family n Q 0 G ∧ ∀ i, 2 < i → G i=F i := by
  have h := info H hn
  have high (x) (hx : x∈used n 2 F) : x<u :=
    (label_le h.1 h.2.1 h.2.2 hx).trans_lt hcap
  obtain ⟨A,hA,_,hAF⟩ := add_row H hn {u,v} (by simp [huv.ne]) (by
    apply Finset.disjoint_left.mpr
    intro x hx hU
    have := high x hU
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    omega) (by simpa [hu] using (show 0 < u ∧ 0 < v by omega)) (by simpa [huv.ne] using hs)
  obtain ⟨G,hG,hGA⟩ := finish_one hA hn
  exact ⟨G,hG,fun i hi => (hGA i (by omega)).trans (hAF i hi)⟩

/-- Every feasible longest-row assignment extends without changing any assigned row. -/
theorem complete_every_core (n : ℕ) (hn : 1≤n) (F : ℕ → Finset ℕ)
    (H : Family n (A047873 n) (n/3) F) :
    ∃ G, Family n (A047873 n) 0 G ∧ ∀ i, n/3 < i → G i=F i := by
  by_cases hL : 9≤n
  · exact complete_large n hL F H
  by_cases h₀ : n/3=0
  · rw [h₀] at H ⊢
    exact ⟨F,H,fun _ _ => rfl⟩
  by_cases h₁ : n/3=1
  · rw [h₁] at H ⊢
    exact finish_one H (by omega)
  have h₂ : n/3=2 := by omega
  rw [h₂] at H ⊢
  have := show 6≤n by omega
  have := show n≤8 by omega
  interval_cases n
  · apply last_pair H (by decide) 21 22 (by decide) (by decide) <;>
      rw [HonakerKeith.exact_max _ (by decide)] <;> norm_num [t]
  · apply last_pair H (by decide) 32 33 (by decide) (by decide) <;>
      rw [HonakerKeith.exact_max _ (by decide)] <;> norm_num [t]
  · apply last_pair H (by decide) 46 48 (by decide) (by decide) <;>
      rw [HonakerKeith.exact_max _ (by decide)] <;> norm_num [t]

end HonakerExtension

theorem HonakerExtension.source_iff_long_cores :
    (type_of% @OMA.S_oeis_a047837.main) ↔
    OMA.R_oeis_a047837_R1.H1 ∧ OMA.R_oeis_a047837_R1.H2 :=
  ⟨HonakerExtension.necessary,fun h => OMA.R_oeis_a047837_R1.main h.1 h.2⟩
