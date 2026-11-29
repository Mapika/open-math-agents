import OMAStatements.S_oeis_a164735

/-!
Wu's 2024 formulas and Kauers–Koutschan, JIS 26 (2023), §6.8, Conjecture 23.
https://oeis.org/A164735 . The formal reduction proves that the source's
least representatives give exactly three distinct raw digit histograms per
cycle. Literal column subtraction confines all nonzero full-width outputs to 21
interior digit-difference signatures. The initial reduction expresses the answer
using two weighted counts. The supplement derives both counts from the single
pointwise equivalence: a histogram belongs to a full-width exact three-cycle at
width n if and only if its digit counts sum to n and it lies in one of the four
displayed sets. Kauers and Koutschan constructed the underlying X and Y cycles
and counted them in 2023. The separate integer-set certificate verifies both
inclusions at every width, proving the outstanding exhaustion of these families.
The final Lean theorem takes the stated equivalence as its sole hypothesis.
-/


namespace KaprekarHistogram
open OMA.S_oeis_a164735

private abbrev Hist := Fin 10 → ℕ

private def hist (x : ℕ) (i : Fin 10) : ℕ :=
  (Nat.digits 10 x).count i.val

private def bag (h : Hist) : Multiset ℕ :=
  ∑ i : Fin 10, Multiset.replicate (h i) i.val

theorem bag_hist (x : ℕ) : bag (hist x) = (Nat.digits 10 x : Multiset ℕ) := by
  apply Multiset.ext.mpr
  intro d
  simp only [bag, Multiset.count_sum', Multiset.count_replicate, Multiset.coe_count]
  by_cases hd : d < 10
  · let j : Fin 10 := ⟨d, hd⟩
    change (∑ i : Fin 10, if i.val = j.val then hist x i else 0) = hist x j
    simp only [Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hm : d ∉ Nat.digits 10 x := fun h => hd (Nat.digits_lt_base (by decide) h)
    have he (i : Fin 10) : i.val ≠ d := fun e => hd (e ▸ i.isLt)
    simp [he, List.count_eq_zero_of_not_mem hm]

private def out (h : Hist) : ℕ :=
  let asc := (bag h).sort (· ≤ ·)
  Nat.ofDigits 10 asc - Nat.ofDigits 10 asc.reverse

theorem out_hist (x : ℕ) : out (hist x) = kaprekar x := by
  simp only [out, bag_hist, Multiset.coe_sort, List.mergeSort_eq_insertionSort, kaprekar]

private def step (h : Hist) : Hist := hist (out h)

theorem step_hist (x : ℕ) : step (hist x) = hist (kaprekar x) := by rw [step, out_hist]

/-- Image of a histogram two steps forward, the periodic number whose digits it controls. -/
private def preceding (h : Hist) := out (step (step h))

end KaprekarHistogram


namespace KaprekarHistogram
open OMA.S_oeis_a164735

/-- The three directed vertices of a positive-width, exact-period-three orbit. -/
private def NumPoint (n x : ℕ) : Prop :=
  kaprekar (kaprekar (kaprekar x)) = x ∧ kaprekar x ≠ x ∧
  numDigits x = n ∧ numDigits (kaprekar x) = n ∧ numDigits (kaprekar (kaprekar x)) = n

private def HistPoint (n : ℕ) (h : Hist) : Prop :=
  step (step (step h)) = h ∧ step h ≠ h ∧
  numDigits (preceding h) = n ∧ numDigits (out h) = n ∧ numDigits (out (step h)) = n

private theorem point_forward {n x : ℕ} (hx : NumPoint n x) :
    HistPoint n (hist x) ∧ preceding (hist x) = x := by
  obtain ⟨h3,h1,hx,hy,hz⟩ := hx
  have hp : preceding (hist x) = x := by simp only [preceding,step_hist,out_hist,h3]
  refine ⟨?_,hp⟩
  unfold HistPoint
  simp only [step_hist, out_hist, h3, hp, true_and]
  refine ⟨?_,hx,hy,hz⟩
  intro he
  have h2 := congrArg out he
  simp only [out_hist] at h2
  exact h1 (h2.symm.trans ((congrArg kaprekar h2).symm.trans h3))

private theorem point_backward {n : ℕ} {h : Hist} (hh : HistPoint n h) :
    NumPoint n (preceding h) ∧ hist (preceding h) = h := by
  obtain ⟨h3,h1,hw0,hw1,hw2⟩ := hh
  have hp : hist (preceding h) = h := h3
  have h0 : kaprekar (preceding h) = out h := by rw [← out_hist, hp]
  have h2 : kaprekar (out h) = out (step h) := (out_hist (out h)).symm
  have h4 : kaprekar (out (step h)) = preceding h := (out_hist (out (step h))).symm
  refine ⟨?_,hp⟩
  unfold NumPoint
  rw [h0,h2,h4]
  exact ⟨rfl, fun e => h1 ((congrArg hist e).trans hp), hw0,hw1,hw2⟩

private theorem point_lt {n x : ℕ} (hx : NumPoint n x) : x < 10^n := by
  have hw := hx.2.2.1
  by_cases hz : x=0
  · subst x
    positivity
  · rw [← hw]
    simpa [numDigits, hz] using Nat.lt_base_pow_length_digits (m:=x) (by decide : 1<10)

private noncomputable def pointSet (n : ℕ) (P : Hist → Prop) : Finset ℕ := by
  classical
  exact (Finset.range (10^n)).filter (fun x => NumPoint n x ∧ P (hist x))

theorem mem_pointSet {n x : ℕ} {P : Hist → Prop} :
    x ∈ pointSet n P ↔ NumPoint n x ∧ P (hist x) := by
  classical
  simp only [pointSet,Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨point_lt h.1,h⟩⟩

/-- A class predicate acts directly on the literal digit multiplicities of the raw states.
No claim of invariance of the predicate under advancement around an orbit is required. -/
private noncomputable def pointEquiv (n : ℕ) (P : Hist → Prop) :
    ↥(pointSet n P) ≃ {h // HistPoint n h ∧ P h} where
  toFun x := ⟨hist x.val,(point_forward (mem_pointSet.mp x.prop).1).1,(mem_pointSet.mp x.prop).2⟩
  invFun h := ⟨preceding h.val, by
    obtain ⟨hx,he⟩ := point_backward h.prop.1
    exact mem_pointSet.mpr ⟨hx, by rw [he]; exact h.prop.2⟩⟩
  left_inv x := Subtype.ext (point_forward (mem_pointSet.mp x.prop).1).2
  right_inv h := Subtype.ext (point_backward h.prop.1).2

theorem point_count (n : ℕ) (P : Hist → Prop) :
    (pointSet n P).card = Nat.card {h // HistPoint n h ∧ P h} := by
  rw [← Nat.card_congr (pointEquiv n P)]
  simp

end KaprekarHistogram

namespace KaprekarHistogram
open OMA.S_oeis_a164735
open scoped Classical

private abbrev HistRaw := HistPoint

theorem raw_count (n : ℕ) (P : Hist → Prop) :
    Nat.card {h // HistRaw n h ∧ P h} =
      (((Finset.range (10^n)).filter fun x =>
        (numDigits x=n ∧ numDigits (kaprekar x)=n ∧ numDigits (kaprekar (kaprekar x))=n ∧
         kaprekar (kaprekar (kaprekar x))=x ∧ kaprekar x≠x) ∧ P (hist x))).card := by
  apply (point_count n P).symm.trans
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  simp only [pointSet,Finset.mem_filter]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨c,d,e,a,b⟩
  · rintro ⟨c,d,e,a,b⟩
    exact ⟨a,b,c,d,e⟩

end KaprekarHistogram


namespace KaprekarHistogram
open OMA.S_oeis_a164735

/-- Decimal subtraction from the low-order end. The second output is the terminal borrow. -/
private def borrow : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | a::as, b::bs, k =>
    let q := if a < b+k then 1 else 0
    let next := borrow as bs q
    ((a + 10*q - (b+k)) :: next.1, next.2)
  | _, _, k => ([], k)

theorem borrow_spec {l r : List ℕ} {k : ℕ} (he : l.length = r.length)
    (hl : ∀ a ∈ l, a < 10) (hr : ∀ b ∈ r, b < 10) (hk : k ≤ 1) :
    let w := borrow l r k
    w.1.length = l.length ∧ (∀ d ∈ w.1, d < 10) ∧ w.2 ≤ 1 ∧
    Nat.ofDigits 10 w.1 + Nat.ofDigits 10 r + k = Nat.ofDigits 10 l + 10^l.length*w.2 := by
  induction l generalizing r k with
  | nil =>
    obtain rfl : r=[] := List.length_eq_zero_iff.mp he.symm
    simp [borrow,hk,Nat.ofDigits]
  | cons a l ih =>
    cases r with
    | nil => simp at he
    | cons b r =>
      have ha := hl a (by simp)
      have hb := hr b (by simp)
      let q := if a < b+k then 1 else 0
      have hq : q ≤ 1 := by dsimp [q]; split <;> omega
      have hcolumn : a + 10*q - (b+k) + b + k = a + 10*q := by
        dsimp [q]; split <;> omega
      have hsmall : a + 10*q - (b+k) < 10 := by dsimp [q]; split <;> omega
      obtain ⟨hlen, hd, ho, hval⟩ := ih (r := r) (by simpa using he)
        (fun d h => hl d (by simp [h])) (fun d h => hr d (by simp [h])) hq
      change ((a + 10*q - (b+k)) :: (borrow l r q).1).length = _ ∧ _ ∧ _ ∧ _
      refine ⟨by simp [hlen],?_,ho,?_⟩
      · intro d hh
        change d ∈ (a + 10*q - (b+k)) :: (borrow l r q).1 at hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact hsmall
        · exact hd _ hh
      · change Nat.ofDigits 10 ((a + 10*q - (b+k)) :: (borrow l r q).1) + _ + _ = _ + 10^((a::l).length)*(borrow l r q).2
        simp only [Nat.ofDigits_cons,List.length_cons,pow_succ]
        linarith only [hcolumn, hval]

theorem digits_after_borrow {l r : List ℕ} (he : l.length = r.length)
    (hl : ∀ a ∈ l, a < 10) (hr : ∀ b ∈ r, b < 10)
    (horder : Nat.ofDigits 10 r ≤ Nat.ofDigits 10 l)
    (hlead : ∀ he : (borrow l r 0).1 ≠ [], (borrow l r 0).1.getLast he ≠ 0) :
    Nat.digits 10 (Nat.ofDigits 10 l - Nat.ofDigits 10 r) = (borrow l r 0).1 := by
  obtain ⟨hlen,hd,ho,hval⟩ := borrow_spec he hl hr (k:=0) (by decide)
  have hr' := Nat.ofDigits_lt_base_pow_length (by decide : 1<10) hd
  rw [hlen] at hr'
  have hz : (borrow l r 0).2 = 0 := by
    by_contra! hh
    have hone : (borrow l r 0).2 = 1 := by omega
    rw [hone,mul_one] at hval
    omega
  rw [hz,mul_zero,add_zero,add_zero] at hval
  rw [show Nat.ofDigits 10 l - Nat.ofDigits 10 r = Nat.ofDigits 10 (borrow l r 0).1 by omega]
  exact Nat.digits_ofDigits _ (by decide) _ hd hlead

end KaprekarHistogram


namespace KaprekarHistogram

private abbrev Pair := ℕ × ℕ
private def gap (p : Pair) := p.2 - p.1
private def Lo (ps : List Pair) := ps.map Prod.fst
private def Hi (ps : List Pair) := ps.map Prod.snd
private def Legal (ps : List Pair) := ∀ p ∈ ps, p.1 < p.2 ∧ p.2 < 10

private theorem borrow_append (l r x y : List ℕ) (k : ℕ) (he : l.length=r.length) :
    borrow (l++x) (r++y) k =
      ((borrow l r k).1 ++ (borrow x y (borrow l r k).2).1, (borrow x y (borrow l r k).2).2) := by
  induction l generalizing r k with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp he.symm
    rfl
  | cons a l ih =>
    cases r with
    | nil => simp at he
    | cons b r =>
      simp only [List.cons_append,borrow,ih r _ (by simpa using he)]

private theorem low_tail (ps : List Pair) (hl : Legal ps) :
    borrow (Lo ps) (Hi ps) 1 = (ps.map (fun p => 9-gap p),1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hh : p.1 < p.2+1 := by omega
    have ht := ih (fun d hd => hl d (by simp [hd]))
    simp only [Lo,Hi,List.map_cons,borrow,if_pos hh, mul_one] at *
    rw [ht]
    have he : p.1+10-(p.2+1) = 9-gap p := by dsimp [gap]; omega
    rw [he]

private theorem high_tail (ps : List Pair) (hl : Legal ps) :
    borrow (Hi ps) (Lo ps) 0 = (ps.map gap,0) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hh : ¬ p.2 < p.1 := by omega
    have ht := ih (fun d hd => hl d (by simp [hd]))
    simp only [Hi,Lo,List.map_cons,borrow,add_zero,if_neg hh,mul_zero] at *
    rw [ht]
    rfl

private theorem middle (z c : ℕ) :
    borrow (List.replicate z c) (List.replicate z c) 1 = (List.replicate z 9,1) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    simp only [List.replicate_succ,borrow, Nat.lt_succ_self, ↓reduceIte, mul_one, ih]
    congr 3; omega

private def negDigits : List Pair → List ℕ
  | [] => []
  | p::ps => (10-gap p) :: ps.map (fun d => 9-gap d)

private def posDigits : List Pair → List ℕ
  | [] => []
  | p::ps => (gap p - 1) :: ps.map gap

private theorem low (ps : List Pair) (hl : Legal ps) (hn : ps ≠ []) :
    borrow (Lo ps) (Hi ps) 0 = (negDigits ps,1) := by
  obtain ⟨p,ps,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hp := hl p (by simp)
  have ht := low_tail ps (fun d hd => hl d (by simp [hd]))
  simp only [Lo,Hi,List.map_cons,borrow,add_zero,if_pos hp.1,mul_one] at *
  rw [ht]
  have he : p.1+10-p.2 = 10-gap p := by dsimp [gap]; omega
  rw [he]; rfl

private theorem high (ps : List Pair) (hl : Legal ps) (hn : ps ≠ []) :
    borrow (Hi ps) (Lo ps) 1 = (posDigits ps,0) := by
  obtain ⟨p,ps,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hp := hl p (by simp)
  have hh : ¬p.2 < p.1+1 := by omega
  have ht := high_tail ps (fun d hd => hl d (by simp [hd]))
  simp only [Lo,Hi,List.map_cons,borrow,if_neg hh,mul_zero,add_zero] at *
  rw [ht]
  have he : p.2-(p.1+1) = gap p-1 := by dsimp [gap]; omega
  rw [he]; rfl

private def ascWord (ps : List Pair) (z c : ℕ) :=
  Lo ps ++ (List.replicate z c ++ Hi ps.reverse)

private def outWord (ps : List Pair) (z : ℕ) :=
  negDigits ps ++ (List.replicate z 9 ++ posDigits ps.reverse)

theorem column_word (ps : List Pair) (z c : ℕ) (hl : Legal ps) (hn : ps ≠ []) :
    borrow (ascWord ps z c) (ascWord ps z c).reverse 0 = (outWord ps z,0) := by
  have hr : (ascWord ps z c).reverse = Hi ps ++ (List.replicate z c ++ Lo ps.reverse) := by
    simp [ascWord,Hi,Lo,List.map_reverse,List.append_assoc]
  rw [hr]
  unfold ascWord outWord
  rw [borrow_append (Lo ps) (Hi ps) _ _ 0 (by simp [Lo,Hi]),low ps hl hn]
  simp only
  rw [borrow_append (List.replicate z c) (List.replicate z c) _ _ 1 rfl,middle]
  simp only
  rw [high ps.reverse (fun p h => hl p (by simpa using h)) (by simpa using hn)]

theorem value_column_word (ps : List Pair) (z c : ℕ) (hl : Legal ps) (hn : ps ≠ [])
    (hc : c < 10) :
    Nat.ofDigits 10 (outWord ps z) =
      Nat.ofDigits 10 (ascWord ps z c) - Nat.ofDigits 10 (ascWord ps z c).reverse := by
  have hword (d : ℕ) (hd : d ∈ ascWord ps z c) : d < 10 := by
    simp only [ascWord,Lo,Hi,List.mem_append,List.mem_map,List.mem_replicate,
      List.mem_reverse] at hd
    rcases hd with ⟨p,hp,rfl⟩ | ⟨_,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (hl p hp).1.trans (hl p hp).2
    · exact hc
    · exact (hl p hp).2
  have hr (d) (hd : d ∈ (ascWord ps z c).reverse) := hword d (by simpa using hd)
  have hspec := borrow_spec (l:=ascWord ps z c) (r:=(ascWord ps z c).reverse)
    (by simp) hword hr (k:=0) (by decide)
  rw [column_word ps z c hl hn] at hspec
  have hval := hspec.2.2.2
  simp only [mul_zero,add_zero] at hval
  omega

open OMA.S_oeis_a164735 in
theorem kaprekar_column_word (x : ℕ) (ps : List Pair) (z c : ℕ) (hl : Legal ps)
    (hn : ps ≠ []) (hc : c < 10)
    (hw : (Nat.digits 10 x).insertionSort (· ≤ ·) = ascWord ps z c) :
    kaprekar x = Nat.ofDigits 10 (outWord ps z) := by
  rw [kaprekar, hw]
  exact (value_column_word ps z c hl hn hc).symm

end KaprekarHistogram


namespace KaprekarHistogram
open OMA.S_oeis_a164735

/-- Peel matching positions at the two ends until the remaining sorted digits are constant. -/
theorem decompose (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (hb : ∀ d ∈ l, d < 10) :
    ∃ ps z c, Legal ps ∧ c < 10 ∧ l = ascWord ps z c := by
  induction l using List.bidirectionalRec with
  | nil => exact ⟨[],0,0,by simp [Legal],by decide,rfl⟩
  | singleton a => exact ⟨[],1,a,by simp [Legal],hb a (by simp),rfl⟩
  | cons_append a l b ih =>
    obtain ⟨h0, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hmid,_,h1⟩ := List.pairwise_append.mp hs'
    have hab : a ≤ b := h0 b (by simp)
    by_cases he : a=b
    · subst b
      refine ⟨[],(a::(l++[a])).length,a,by simp [Legal],hb a (by simp),?_⟩
      simp only [ascWord,Lo,Hi,List.map_nil,List.reverse_nil,List.nil_append,List.append_nil]
      apply List.eq_replicate_length.mpr
      intro d hd
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | hm | rfl
      · rfl
      · exact le_antisymm (h1 d hm a (by simp)) (h0 d (by simp [hm]))
      · rfl
    · obtain ⟨ps,z,c,hps,hc,hd⟩ := ih hmid (fun d hm => hb d (by simp [hm]))
      refine ⟨(a,b)::ps,z,c,?_,hc,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact ⟨lt_of_le_of_ne hab he, hb b (by simp)⟩
        · exact hps p hp
      · simp [hd, ascWord, Lo, Hi, List.append_assoc]

theorem exists_kaprekar_word (x : ℕ) :
    kaprekar x = 0 ∨ ∃ ps z c, Legal ps ∧ ps ≠ [] ∧ c < 10 ∧
      (Nat.digits 10 x).insertionSort (· ≤ ·) = ascWord ps z c ∧
      kaprekar x = Nat.ofDigits 10 (outWord ps z) := by
  let l := (Nat.digits 10 x).insertionSort (· ≤ ·)
  have hs : l.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hb : ∀ d ∈ l, d < 10 := fun d hd => Nat.digits_lt_base (by decide)
     ((List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)).mem_iff.mp hd)
  obtain ⟨ps,z,c,hp,hc,he⟩ := decompose l hs hb
  by_cases hn : ps=[]
  · subst ps
    change (Nat.digits 10 x).insertionSort (· ≤ ·) = ascWord [] z c at he
    left
    simp [kaprekar,he,ascWord,Hi,Lo]
  · exact Or.inr ⟨ps,z,c,hp,hn,hc,he,kaprekar_column_word x ps z c hp hn hc he⟩

end KaprekarHistogram

namespace KaprekarHistogram
open OMA.S_oeis_a164735

theorem outWord_digits (ps : List Pair) (z c : ℕ) (hl : Legal ps) (hn : ps ≠ []) (hc : c < 10) :
    (outWord ps z).length = (ascWord ps z c).length ∧ ∀ d ∈ outWord ps z, d < 10 := by
  have hr (d) (hd : d ∈ ascWord ps z c) : d < 10 := by
    simp only [ascWord,Lo,Hi,List.mem_append,List.mem_map,List.mem_replicate,List.mem_reverse] at hd
    rcases hd with ⟨p,hp,rfl⟩ | ⟨_,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (hl p hp).1.trans (hl p hp).2
    · exact hc
    · exact (hl p hp).2
  have hspec := borrow_spec (l:=ascWord ps z c) (r:=(ascWord ps z c).reverse)
    (by simp) hr (fun d h => hr d (by simpa using h)) (k:=0) (by decide)
  rw [column_word ps z c hl hn] at hspec
  exact ⟨hspec.1,hspec.2.1⟩

theorem digit_word_of_width (x : ℕ) (hx : kaprekar x ≠ 0)
    (hw : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length) :
    ∃ ps z c, Legal ps ∧ ps ≠ [] ∧ c < 10 ∧
      (Nat.digits 10 x).insertionSort (· ≤ ·) = ascWord ps z c ∧
      Nat.digits 10 (kaprekar x) = outWord ps z := by
  obtain h | ⟨ps,z,c,hp,hn,hc,hin,hout⟩ := exists_kaprekar_word x
  · contradiction
  obtain ⟨hl,hd⟩ := outWord_digits ps z c hp hn hc
  refine ⟨ps,z,c,hp,hn,hc,hin, Nat.ofDigits_inj_of_len_eq (by decide : 1<10) ?_ ?_ ?_ ?_⟩
  · rw [hw,hl,← hin,List.length_insertionSort]
  · exact fun d h => Nat.digits_lt_base (by decide) h
  · exact hd
  · rwa [Nat.ofDigits_digits]

end KaprekarHistogram


namespace KaprekarHistogram
open OMA.S_oeis_a164735

private def atDigit (i e : ℕ) : ℤ := if e=i then 1 else 0

private def correction (H L i : ℕ) : ℤ :=
  atDigit i (10-H) - atDigit i (9-H) + atDigit i (L-1) - atDigit i L

private def base (ps : List Pair) (i : ℕ) : ℤ :=
  ((ps.map gap).count i : ℤ) + ((ps.map (fun p => 9-gap p)).count i : ℤ)

private theorem count_head (l : List ℕ) (i e : ℕ) :
    ((e::l).count i : ℤ) = (l.count i : ℤ) + atDigit i e := by
  by_cases h : e=i <;> simp [atDigit,h]

private theorem count_neg (ps : List Pair) (p : Pair) (i : ℕ) :
    ((negDigits (p::ps)).count i : ℤ) =
      (((p::ps).map (fun p => 9-gap p)).count i : ℤ) +
      atDigit i (10-gap p) - atDigit i (9-gap p) := by
  simp only [negDigits,List.map_cons,count_head]; ring

private theorem count_pos (ps : List Pair) (p : Pair) (i : ℕ) :
    ((posDigits (p::ps)).count i : ℤ) =
      (((p::ps).map gap).count i : ℤ) + atDigit i (gap p-1) - atDigit i (gap p) := by
  simp only [posDigits,List.map_cons,count_head]; ring

theorem word_histogram (ps : List Pair) (z i : ℕ) (hn : ps ≠ []) :
    ((outWord ps z).count i : ℤ) = base ps i + (if i=9 then (z:ℤ) else 0) +
      correction (gap (ps.head hn)) (gap (ps.getLast hn)) i := by
  have hl : ((negDigits ps).count i : ℤ) =
      ((ps.map (fun p => 9-gap p)).count i : ℤ) +
      atDigit i (10-gap (ps.head hn)) - atDigit i (9-gap (ps.head hn)) := by
    cases ps with
    | nil => contradiction
    | cons p ps => exact count_neg ps p i
  have hr (qs : List Pair) (hn' : qs ≠ []) : ((posDigits qs).count i : ℤ) =
      ((qs.map gap).count i : ℤ) + atDigit i (gap (qs.head hn')-1) - atDigit i (gap (qs.head hn')) := by
    cases qs with
    | nil => contradiction
    | cons p qs => exact count_pos qs p i
  simp only [outWord,List.count_append,Nat.cast_add]
  rw [hl,hr ps.reverse (by simpa using hn)]
  simp only [List.head_reverse,List.map_reverse,List.count_reverse,base,correction]
  have hz : ((List.replicate z 9).count i : ℤ) = (if i=9 then (z:ℤ) else 0) := by
    by_cases h : i=9
    · subst i; simp
    · simp only [List.count_replicate,if_neg h,beq_eq_false_iff_ne.mpr (Ne.symm h)]
      simp
  rw [hz]; ring

private theorem base_symmetric (ps : List Pair) (hl : Legal ps) (i : ℕ) (hi : i ≤ 9) :
    base ps (9-i) = base ps i := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hg : gap p ≤ 9 := by dsimp [gap]; omega
    have h1 : (gap p = 9-i) ↔ 9-gap p = i := by omega
    have h2 : (9-gap p = 9-i) ↔ gap p = i := by omega
    have ht := ih (fun d hd => hl d (by simp [hd]))
    unfold base at *
    simp only [List.map_cons,count_head,atDigit,h1,h2]
    linarith only [ht]

theorem interior_differences (ps : List Pair) (z : ℕ) (hn : ps ≠ []) (hl : Legal ps)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) :
    ((outWord ps z).count (9-i) : ℤ) - (outWord ps z).count i =
      correction (gap (ps.head hn)) (gap (ps.getLast hn)) (9-i) -
        correction (gap (ps.head hn)) (gap (ps.getLast hn)) i := by
  rw [word_histogram ps z (9-i) hn,word_histogram ps z i hn,base_symmetric ps hl i (by omega)]
  simp only [if_neg (by omega : 9-i ≠ 9),if_neg (by omega : i≠9),add_zero]
  ring

end KaprekarHistogram

namespace KaprekarHistogram

private theorem correction_extremes (H L : ℕ) (hl : 1 ≤ L) (hle : L ≤ H) (hh : H ≤ 9) :
    (-2 : ℤ) ≤ correction H L 9 - correction H L 0 := by
  have p : 9-H ≠ 9 := by omega
  have q : 10-H ≠ 0 := by omega
  have r : L-1 ≠ 9 := by omega
  have s : L ≠ 0 := by omega
  simp only [correction,atDigit,if_neg p,if_neg q,if_neg r,if_neg s]
  split <;> split <;> split <;> split <;> omega

theorem outer_bound (ps : List Pair) (z : ℕ) (hn : ps ≠ []) (hl : Legal ps)
    (hle : gap (ps.getLast hn) ≤ gap (ps.head hn)) :
    (-2 : ℤ) ≤ ((outWord ps z).count 9 : ℤ) - (outWord ps z).count 0 := by
  have hp := hl (ps.head hn) (List.head_mem hn)
  have hq := hl (ps.getLast hn) (List.getLast_mem hn)
  have hc := correction_extremes (gap (ps.head hn)) (gap (ps.getLast hn))
    (by dsimp [gap]; omega) hle (by dsimp [gap]; omega)
  rw [word_histogram ps z 9 hn,word_histogram ps z 0 hn]
  have hb := base_symmetric ps hl 0 (by decide)
  simp only [Nat.sub_zero] at hb
  simp only [show ¬(0:ℕ)=9 by decide, ↓reduceIte]
  omega

end KaprekarHistogram


namespace KaprekarHistogram
open OMA.S_oeis_a164735

private theorem gap_extrema (ps : List Pair) (z c : ℕ) (hl : Legal ps) (hn : ps ≠ [])
    (hs : (ascWord ps z c).Pairwise (· ≤ ·)) :
    1 ≤ gap (ps.getLast hn) ∧ gap (ps.getLast hn) ≤ gap (ps.head hn) ∧ gap (ps.head hn) ≤ 9 := by
  have hf := hl (ps.head hn) (List.head_mem hn)
  have hb := hl (ps.getLast hn) (List.getLast_mem hn)
  have hs1 := (List.pairwise_append.mp hs).1
  have hs2 := (List.pairwise_append.mp (List.pairwise_append.mp hs).2.1).2.1
  obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hlow : q.1 ≤ ((q::qs).getLast hn).1 := by
    change (q.1 :: Lo qs).Pairwise (· ≤ ·) at hs1
    have hm := List.getLast_mem hn
    rcases List.mem_cons.mp hm with he | hm
    · simp [he]
    · exact (List.pairwise_cons.mp hs1).1 _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have hhi : ((q::qs).getLast hn).2 ≤ q.2 := by
    simp only [List.reverse_cons,Hi,List.map_append,List.map_cons,List.map_nil] at hs2
    have hm' := List.getLast_mem hn
    rcases List.mem_cons.mp hm' with he | hm
    · simp [he]
    · exact (List.pairwise_append.mp hs2).2.2 _ (List.mem_map.mpr ⟨_,by simpa using hm,rfl⟩) _ (by simp)
  simp only [List.head_cons] at hf ⊢
  dsimp [gap] at *
  omega

private def template (H L : ℕ) (i : Fin 4) : ℤ :=
  correction H L (9-(i.val+1)) - correction H L (i.val+1)

private def templates : Finset (Fin 4 → ℤ) :=
  (Finset.Icc 1 9).biUnion (fun H => (Finset.Icc 1 H).image (template H))

theorem template_count : templates.card = 21 := by decide

private def signature (x : ℕ) (i : Fin 4) : ℤ :=
  ((Nat.digits 10 x).count (9-(i.val+1)) : ℤ) - (Nat.digits 10 x).count (i.val+1)

/-- Every nonzero full-width output lies in the same 21 integer template classes as the certificate. -/
theorem image_mem_templates {x : ℕ} (hx : kaprekar x ≠ 0)
    (hw : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length) :
    signature (kaprekar x) ∈ templates := by
  obtain ⟨ps,z,c,hl,hn,_,hin,hout⟩ := digit_word_of_width x hx hw
  have hs := (List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x))
  rw [hin] at hs
  obtain ⟨hl1,hle,h9⟩ := gap_extrema ps z c hl hn hs
  refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_Icc.mpr ⟨by omega,h9⟩, Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨hl1,hle⟩,?_⟩⟩
  funext i
  unfold signature template
  rw [hout]
  exact (interior_differences ps z hn hl (i.val+1) (by omega) (by omega)).symm

end KaprekarHistogram

namespace KaprekarHistogram
open OMA.S_oeis_a164735

private def surplus (x : ℕ) : ℤ := ((Nat.digits 10 x).count 9 : ℤ) - (Nat.digits 10 x).count 0

theorem image_surplus {x : ℕ} (hx : kaprekar x ≠ 0)
    (hw : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length) :
    -2 ≤ surplus (kaprekar x) := by
  obtain ⟨ps,z,c,hl,hn,_,hin,hout⟩ := digit_word_of_width x hx hw
  have hs := (List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x))
  rw [hin] at hs
  obtain ⟨_,hle,_⟩ := gap_extrema ps z c hl hn hs
  rw [surplus,hout]
  exact outer_bound ps z hn hl hle

theorem periodic_templates {x n : ℕ}
    (hw : numDigits x = n) (hw2 : numDigits (kaprekar (kaprekar x)) = n)
    (h3 : kaprekar (kaprekar (kaprekar x)) = x) (h1 : kaprekar x ≠ x) :
    signature x ∈ templates ∧ -2 ≤ surplus x := by
  have hz : kaprekar 0 = 0 := rfl
  have hx : x ≠ 0 := by rintro rfl; exact h1 hz
  have hy : kaprekar (kaprekar x) ≠ 0 := fun hy => hx (h3.symm.trans ((congrArg kaprekar hy).trans hz))
  have h0 : kaprekar (kaprekar (kaprekar x)) ≠ 0 := fun he => hx (h3.symm.trans he)
  have hd : (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length =
      (Nat.digits 10 (kaprekar (kaprekar x))).length := by
    rw [h3]
    simpa [numDigits,hx,hy] using hw.trans hw2.symm
  simpa only [h3] using And.intro (image_mem_templates h0 hd) (image_surplus h0 hd)

end KaprekarHistogram


namespace KaprekarHistogram
open OMA.S_oeis_a164735

private def histSignature (h : Hist) (i : Fin 4) : ℤ :=
   (h ⟨9-(i.val+1),by omega⟩ : ℤ) - h ⟨i.val+1,by omega⟩

private def inDomain (h : Hist) : Prop := histSignature h ∈ templates ∧ (-2:ℤ) ≤ (h 9:ℤ) - h 0

theorem raw_inDomain {n : ℕ} {h : Hist} (hh : HistRaw n h) : inDomain h := by
  let H : {h // HistPoint n h ∧ True} := ⟨h,hh,trivial⟩
  let X := (pointEquiv n (fun _ => True)).symm H
  have hex : hist X.val = h := congrArg Subtype.val ((pointEquiv n (fun _ => True)).apply_symm_apply H)
  have hx := (mem_pointSet.mp X.prop).1
  obtain ⟨h3,h1,hw,_,hw2⟩ := hx
  have hs := periodic_templates hw hw2 h3 h1
  rw [← hex]
  exact hs

theorem restricted_count (n : ℕ) (P : Hist → Prop) :
    Nat.card {h // HistRaw n h ∧ P h} = Nat.card {h // inDomain h ∧ HistRaw n h ∧ P h} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun h => ⟨fun e => ⟨raw_inDomain e.1,e⟩,fun e => e.2⟩)

end KaprekarHistogram

namespace KaprekarCycles
open OMA.S_oeis_a164735 Finset
open scoped Classical
private abbrev f := kaprekar

private def raw (n x : ℕ) : Prop :=
  numDigits x=n ∧ numDigits (f x)=n ∧ numDigits (f (f x))=n ∧ f (f (f x))=x ∧ f x≠x

private def orb (x : ℕ) : Finset ℕ := {x,f x,f (f x)}

private theorem bound (x : ℕ) : x < 10^numDigits x := by
  by_cases z : x=0
  · simp [z,numDigits]
  · simpa [numDigits,z] using (Nat.lt_base_pow_length_digits (m:=x) (by decide : 1<10))

private theorem distinct3 {n x} (h : raw n x) : f (f x)≠x ∧ f (f x)≠f x := by
  obtain ⟨_,_,_,ret,diff⟩ := h
  constructor
  · intro e; exact diff ((congrArg f e).symm.trans ret)
  · intro e; exact diff (e.symm.trans ((congrArg f e).symm.trans ret))

private theorem rotate {n x} (h : raw n x) : raw n (f x) := by
  obtain ⟨diff₂,diff₁⟩ := distinct3 h
  obtain ⟨w₀,w₁,w₂,ret,_⟩ := h
  exact ⟨w₁,w₂,by rw [ret]; exact w₀,congrArg f ret,diff₁⟩

private theorem orb_next {n x} (h : raw n x) : orb (f x) = orb x := by
  ext y
  simp only [orb,Finset.mem_insert,Finset.mem_singleton,h.2.2.2.1]
  tauto

private theorem member {n x y} (h : raw n x) (hy : y ∈ orb x) : raw n y ∧ orb y=orb x := by
  simp only [orb,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨h,rfl⟩
  · exact ⟨rotate h,orb_next h⟩
  · exact ⟨rotate (rotate h),(orb_next (rotate h)).trans (orb_next h)⟩

private theorem rep_iff {n x : ℕ} :
    IsRep n x ↔ raw n x ∧ ∀ y∈orb x, x≤y := by
  constructor
  · rintro ⟨w,ret,non,tr⟩
    have f1 := tr 1 (by decide)
    have f2 := tr 2 (by decide)
    have diff := non 1 (by decide)
    refine ⟨⟨w,f1.1,f2.1,ret,diff⟩,?_⟩
    intro y hy
    simp only [orb,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · rfl
    · exact f1.2
    · exact f2.2
  · rintro ⟨h,low⟩
    have d := distinct3 h
    obtain ⟨w,w₁,w₂,ret,diff⟩ := h
    refine ⟨w,ret,?_,?_⟩
    · intro j hj
      obtain ⟨lb,ub⟩ := Finset.mem_Ico.mp hj
      interval_cases j
      · exact diff
      · exact d.1
    · intro j hj
      interval_cases j
      · exact ⟨w,le_rfl⟩
      · exact ⟨w₁,low _ (by simp [orb])⟩
      · exact ⟨w₂,low _ (by simp [orb])⟩

private theorem orbit_count (n : ℕ) :
    ((Finset.range (10^n)).filter (raw n)).card = 3*a n := by
  classical
  let reps := (Finset.range (10^n)).filter (IsRep n)
  have cover : (Finset.range (10^n)).filter (raw n) = reps.biUnion orb := by
    ext x
    constructor
    · intro hx
      have h := (Finset.mem_filter.mp hx).2
      have non : (orb x).Nonempty := ⟨x,by simp [orb]⟩
      let r := (orb x).min' non
      have mr : r∈orb x := Finset.min'_mem _ _
      have ⟨hr,eq⟩ := member h mr
      have mem : r∈reps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (hr.1 ▸ bound r),rep_iff.mpr ⟨hr,fun y hy => Finset.min'_le _ y (by rwa [← eq])⟩⟩
      exact Finset.mem_biUnion.mpr ⟨r,mem,by rw [eq]; simp only [orb,Finset.mem_insert, true_or]⟩
    · intro hx
      obtain ⟨r,mem,hr⟩ := Finset.mem_biUnion.mp hx
      have h := (member (rep_iff.mp (Finset.mem_filter.mp mem).2).1 hr).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h.1 ▸ bound x),h⟩
  have dis : (↑reps : Set ℕ).PairwiseDisjoint orb := by
    intro i hi j hj ne
    have h := rep_iff.mp (Finset.mem_filter.mp hi).2
    have g := rep_iff.mp (Finset.mem_filter.mp hj).2
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have eq := (member h.1 hxi).2.symm.trans (member g.1 hxj).2
    have ij := h.2 j (by rw [eq]; simp only [orb,Finset.mem_insert, true_or])
    have ji := g.2 i (by rw [←eq]; simp only [orb,Finset.mem_insert,true_or])
    exact ne (le_antisymm ij ji)
  rw [cover,Finset.card_biUnion dis]
  have sz (r) (hr : r∈reps) : (orb r).card=3 := by
    have h := (rep_iff.mp (Finset.mem_filter.mp hr).2).1
    obtain ⟨d,e⟩ := distinct3 h
    have dx := Ne.symm h.2.2.2.2
    have dy := Ne.symm d
    have dz := Ne.symm e
    simp only [orb,Finset.card_insert_of_notMem,Finset.mem_insert,Finset.mem_singleton,dx,dy,dz,
      or_self,not_false_eq_true,Finset.card_singleton]
  rw [Finset.sum_congr rfl sz,Finset.sum_const,smul_eq_mul,mul_comm]
  rfl
end KaprekarCycles

namespace KaprekarCycles
open PowerSeries OMA.S_oeis_a164735
private def geo (d : ℕ) : PowerSeries ℤ := mk (fun n => if d ∣ n then 1 else 0)
private theorem geo_identity {d : ℕ} (hd : 0<d) : geo d * (1-X^d) = 1 := by
  ext n
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',coeff_one]
  by_cases h : d≤n
  · rw [if_pos h]
    simp only [geo,coeff_mk,Nat.dvd_sub_iff_left h (dvd_refl d),sub_self]
    rw [if_neg (by omega)]
  · rw [if_neg h,sub_zero,geo,coeff_mk]
    by_cases hn : n=0
    · simp [hn]
    · rw [if_neg hn,if_neg (fun he => h (Nat.le_of_dvd (by omega) he))]

private def matching (h : Fin 10 → ℕ) := h 1 = h 8 ∧ h 2 = h 7 ∧ h 3 = h 6 ∧ h 4 = h 5

private noncomputable def family (P : (Fin 10 → ℕ) → Prop) : PowerSeries ℤ :=
  mk (fun n => (Nat.card {h // KaprekarHistogram.HistPoint n h ∧ P h} : ℤ))

open scoped Classical

private theorem hist_subset (n : ℕ) (P : (Fin 10 → ℕ) → Prop) :
    Nat.card {h // KaprekarHistogram.HistPoint n h ∧ P h} =
      (((Finset.range (10^n)).filter (raw n)).filter (fun x => P (KaprekarHistogram.hist x))).card := by
  classical
  rw [KaprekarHistogram.raw_count]
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨hr,hw,hP⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr,hw⟩,hP⟩
  · intro hx
    obtain ⟨hr,hP⟩ := Finset.mem_filter.mp hx
    obtain ⟨hr,hw⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hr,hw,hP⟩

private theorem partition : 3 * mk (fun n => (a n : ℤ)) = family matching + family (fun h => ¬matching h) := by
  classical
  ext n
  rw [show 3 * mk (fun j => (a j : ℤ)) = mk (fun j => (a j : ℤ)) + mk (fun j => (a j : ℤ)) + mk (fun j => (a j : ℤ)) by ring]
  simp only [family,map_add,coeff_mk,hist_subset]
  let A := (Finset.range (10^n)).filter (raw n)
  have h : A.card = 3*a n := orbit_count n
  have split := Finset.card_filter_add_card_filter_not (s:=A) (fun x => matching (KaprekarHistogram.hist x))
  let P := fun x => matching (KaprekarHistogram.hist x)
  have coherent (D E : DecidablePred (fun x => ¬P x)) :
      (@Finset.filter _ _ D A).card = (@Finset.filter _ _ E A).card := by
    rw [Subsingleton.elim D E]
  have eq := coherent (fun x => @instDecidableNot (P x) (Classical.propDecidable _))
    (fun x => Classical.propDecidable _)
  dsimp only [A,P] at split h eq
  omega

private theorem gf_algebra {A S T : PowerSeries ℤ} (allA : 3*A=S+T)
    (hs : S = X^8*geo 9*(geo 2^5-geo 2^2*geo 6))
    (ht : T = 3*(X^8*geo 2^3)) :
    A*((X-1)^6*(X+1)^5*(X^2-X+1)*(X^2+X+1)^2*(X^6+X^3+1)) =
       X*(-X^24+X^22+X^18-X^16+X^15-X^13+X^7) := by
  let q : PowerSeries ℤ := 1-X^2
  let r : PowerSeries ℤ := 1-X^6
  let t : PowerSeries ℤ := 1-X^9
  have hq : geo 2*q=1 := geo_identity (by decide)
  have hr : geo 6*r=1 := geo_identity (by decide)
  have hT : geo 9*t=1 := geo_identity (by decide)
  have hn : (3:PowerSeries ℤ)*q ≠ 0 := by
    apply mul_ne_zero (by
      intro h
      have hc := congrArg (constantCoeff (R:=ℤ)) h
      rw [map_ofNat,map_zero] at hc
      omega)
    intro he
    rw [he,mul_zero] at hq
    exact zero_ne_one hq
  apply mul_right_cancel₀ hn
  calc
    _ = (3*A)*(q^5*r*t) := by dsimp [q,r,t]; ring
    _ = (S+T)*(q^5*r*t) := by rw [allA]
    _ = X^8*((geo 9*t)*(geo 2*q)^5*r-(geo 9*t)*(geo 2*q)^2*(geo 6*r)*q^3)
          +3*X^8*(geo 2*q)^3*q^2*r*t := by rw [hs,ht]; ring
    _ = _ := by rw [hq,hr,hT]; dsimp [q,r,t]; ring


private theorem recurrence (gf : mk (fun n => (a n : ℤ))*((X-1)^6*(X+1)^5*(X^2-X+1)*(X^2+X+1)^2*(X^6+X^3+1)) = X*(-X^24+X^22+X^18-X^16+X^15-X^13+X^7)) :
    ∀ n : ℕ, 25 < n → (a n : ℤ) =
        4 * a (n - 2) - 6 * a (n - 4) + 5 * a (n - 6) - 5 * a (n - 8) + a (n - 9) + 6
        * a (n - 10) - 4 * a (n - 11) - 4 * a (n - 12) + 6 * a (n - 13) + a (n - 14) -
        5 * a (n - 15) + 5 * a (n - 17) - 6 * a (n - 19) + 4 * a (n - 21) - a (n - 23) := by
  intro n hn
  let F := mk (fun j => (a j : ℤ))
  have expanded : F-4 • (F*X^2)+6 • (F*X^4)-5 • (F*X^6)+5 • (F*X^8)-(F*X^9)-6 • (F*X^10)+4 • (F*X^11)+4 • (F*X^12)-6 • (F*X^13)-(F*X^14)+5 • (F*X^15)-5 • (F*X^17)+6 • (F*X^19)-4 • (F*X^21)+(F*X^23) =
      (-X^25+X^23+X^19-X^17+X^16-X^14+X^8 : PowerSeries ℤ) := by
    calc
      _ = F*((X-1)^6*(X+1)^5*(X^2-X+1)*(X^2+X+1)^2*(X^6+X^3+1)) := by simp only [nsmul_eq_mul]; ring
      _ = X*(-X^24+X^22+X^18-X^16+X^15-X^13+X^7) := gf
      _ = _ := by ring
  have hc := congrArg (coeff (R:=ℤ) n) expanded
  simp only [map_add,map_sub,map_neg,map_nsmul,coeff_mul_X_pow',coeff_X_pow] at hc
  simp only [if_pos (by omega : 2 ≤ n),if_pos (by omega : 4 ≤ n),if_pos (by omega : 6 ≤ n),if_pos (by omega : 8 ≤ n),if_pos (by omega : 9 ≤ n),if_pos (by omega : 10 ≤ n),if_pos (by omega : 11 ≤ n),if_pos (by omega : 12 ≤ n),if_pos (by omega : 13 ≤ n),if_pos (by omega : 14 ≤ n),if_pos (by omega : 15 ≤ n),if_pos (by omega : 17 ≤ n),if_pos (by omega : 19 ≤ n),if_pos (by omega : 21 ≤ n),if_pos (by omega : 23 ≤ n),if_neg (by omega : n ≠ 25),if_neg (by omega : n ≠ 23),if_neg (by omega : n ≠ 19),if_neg (by omega : n ≠ 17),if_neg (by omega : n ≠ 16),if_neg (by omega : n ≠ 14),if_neg (by omega : n ≠ 8), F,coeff_mk,nsmul_eq_mul] at hc
  norm_num1 at hc
  linarith only [hc]


/-- Number of representations as a nonnegative weighted sum. Each nonzero
weight contributes one choice for each of its multiples through n. -/
private def ways (ds : List ℕ) : ℕ → ℕ :=
  ds.foldr (fun d next n => ∑ i ∈ Finset.range (n+1), if d ∣ i then next (n-i) else 0)
      (fun n => if n=0 then 1 else 0)

private def shifted (ds : List ℕ) (n : ℕ) := if 8≤n then ways ds (n-8) else 0

private theorem ways_coeff (ds : List ℕ) (n : ℕ) :
    coeff n ((ds.map geo).prod) = (ways ds n : ℤ) := by
  induction ds generalizing n with
  | nil => simp [ways, coeff_one]
  | cons d ds ih =>
    simp only [List.map_cons,List.prod_cons,coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (geo d) * coeff j ((ds.map geo).prod))]
    simp only [ways,List.foldr_cons,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    by_cases h : d ∣ i <;> simp [geo,ways,h]

private theorem shifted_coeff (ds : List ℕ) (n : ℕ) :
    coeff n (X^8*(ds.map geo).prod) = (shifted ds n : ℤ) := by
  rw [coeff_X_pow_mul',ways_coeff]
  by_cases h : 8≤n <;> simp [shifted,h]

private theorem three_times (F : PowerSeries ℤ) (n : ℕ) :
    coeff n (3*F) = 3*coeff n F := by
  rw [show 3*F=F+F+F by ring,map_add,map_add]; ring

private theorem family_formulas
    (h1 : ∀ n, coeff n (family matching) + (shifted [9,2,2,6] n : ℤ) =
      (shifted [9,2,2,2,2,2] n : ℤ))
    (h2 : ∀ n, coeff n (family (fun h => ¬matching h)) = 3*(shifted [2,2,2] n : ℤ)) :
    type_of% @OMA.S_oeis_a164735.main := by
  have sym : family matching = X^8*geo 9*(geo 2^5-geo 2^2*geo 6) := by
    ext n
    have eq₁ : (X^8*geo 9*(geo 2^5-geo 2^2*geo 6) : PowerSeries ℤ) =
        X^8*([9,2,2,2,2,2].map geo).prod-X^8*([9,2,2,6].map geo).prod := by
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]; ring
    rw [eq₁,map_sub,shifted_coeff,shifted_coeff]
    linarith only [h1 n]
  have except : family (fun h => ¬matching h) = 3*(X^8*geo 2^3) := by
    ext n
    have eq₂ : (X^8*geo 2^3 : PowerSeries ℤ) = X^8*([2,2,2].map geo).prod := by
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]; ring
    rw [three_times,eq₂,shifted_coeff]
    exact h2 n
  have h := gf_algebra partition sym except
  exact ⟨recurrence h,h⟩
end KaprekarCycles

namespace OMA.R_oeis_a164735_R1
open PowerSeries KaprekarCycles KaprekarHistogram OMA.S_oeis_a164735
open scoped Classical

/-- Count with multiplicity three the orbits having matching counts in digit
pairs (1,8), (2,7), (3,6), (4,5). Removing the diagonal where the three
cycled coordinates agree subtracts the representations with weights 9,2,2,6. -/
def H1 : Prop := ∀ n : ℕ,
  let W (ds : List ℕ) := if 8 ≤ n then
    ds.foldr (fun d (next : ℕ → ℕ) m => ∑ i ∈ Finset.range (m+1),
      if d ∣ i then next (m-i) else 0) (fun m => if m=0 then 1 else 0) (n-8) else 0
  let output (h : Fin 10 → ℕ) :=
    let ds := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
    Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse
  let step (h : Fin 10 → ℕ) (i : Fin 10) := (Nat.digits 10 (output h)).count i.val
  let live (h : Fin 10 → ℕ) := step (step (step h))=h ∧ step h≠h ∧
    numDigits (output (step (step h)))=n ∧ numDigits (output h)=n ∧ numDigits (output (step h))=n
  let ind (i j : ℕ) : ℤ := if j=i then 1 else 0
  let cor (H L i : ℕ) := ind i (10-H) - ind i (9-H) + ind i (L-1) - ind i L
  let sig (H L : ℕ) (i : Fin 4) := cor H L (9-(i.val+1)) - cor H L (i.val+1)
  let domain (h : Fin 10 → ℕ) :=
    (fun i : Fin 4 => (h ⟨9-(i.val+1),by omega⟩ : ℤ) - h ⟨i.val+1,by omega⟩) ∈
      (Finset.Icc 1 9).biUnion (fun H => (Finset.Icc 1 H).image (sig H)) ∧ (-2 : ℤ) ≤ (h 9 : ℤ) - h 0
  let balanced (h : Fin 10 → ℕ) := h 1 = h 8 ∧ h 2 = h 7 ∧ h 3 = h 6 ∧ h 4 = h 5
  Nat.card {h // domain h ∧ live h ∧ balanced h} + W [9,2,2,6] = W [9,2,2,2,2,2]

/-- The three exceptional histogram classes make one orbit for every
representation of n-8 as twice the sum of three nonnegative coordinates. -/
def H2 : Prop := ∀ n : ℕ,
  let W (ds : List ℕ) := if 8 ≤ n then
    ds.foldr (fun d (next : ℕ → ℕ) m => ∑ i ∈ Finset.range (m+1),
      if d ∣ i then next (m-i) else 0) (fun m => if m=0 then 1 else 0) (n-8) else 0
  let output (h : Fin 10 → ℕ) :=
    let ds := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
    Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse
  let step (h : Fin 10 → ℕ) (i : Fin 10) := (Nat.digits 10 (output h)).count i.val
  let live (h : Fin 10 → ℕ) := step (step (step h))=h ∧ step h≠h ∧
    numDigits (output (step (step h)))=n ∧ numDigits (output h)=n ∧ numDigits (output (step h))=n
  let ind (i j : ℕ) : ℤ := if j=i then 1 else 0
  let cor (H L i : ℕ) := ind i (10-H) - ind i (9-H) + ind i (L-1) - ind i L
  let sig (H L : ℕ) (i : Fin 4) := cor H L (9-(i.val+1)) - cor H L (i.val+1)
  let domain (h : Fin 10 → ℕ) :=
    (fun i : Fin 4 => (h ⟨9-(i.val+1),by omega⟩ : ℤ) - h ⟨i.val+1,by omega⟩) ∈
      (Finset.Icc 1 9).biUnion (fun H => (Finset.Icc 1 H).image (sig H)) ∧ (-2 : ℤ) ≤ (h 9 : ℤ) - h 0
  let balanced (h : Fin 10 → ℕ) := h 1 = h 8 ∧ h 2 = h 7 ∧ h 3 = h 6 ∧ h 4 = h 5
  Nat.card {h // domain h ∧ live h ∧ ¬balanced h} = 3*W [2,2,2]

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164735.main := by
  classical
  intro h1 h2
  apply family_formulas
  · intro n
    have h : Nat.card {h // inDomain h ∧ HistRaw n h ∧ matching h} +
        shifted [9,2,2,6] n = shifted [9,2,2,2,2,2] n := h1 n
    simp only [family,coeff_mk]
    rw [restricted_count n matching]
    exact_mod_cast h
  · intro n
    have h : Nat.card {h // inDomain h ∧ HistRaw n h ∧ ¬matching h} =
        3*shifted [2,2,2] n := h2 n
    simp only [family,coeff_mk]
    rw [restricted_count n (fun h => ¬matching h)]
    exact_mod_cast h
end OMA.R_oeis_a164735_R1


namespace KaprekarWeights

def Coords : List ℕ → Type
  | [] => Unit
  | _::ds => ℕ × Coords ds

def mass : (ds : List ℕ) → Coords ds → ℕ
  | [], _ => 0
  | d::ds, v => d*v.1 + mass ds v.2

def Sol (ds : List ℕ) (n : ℕ) := {v : Coords ds // mass ds v = n}

def ways (ds : List ℕ) : ℕ → ℕ :=
  ds.foldr (fun d next n => ∑ i ∈ Finset.range (n+1), if d ∣ i then next (n-i) else 0)
      (fun n => if n=0 then 1 else 0)

private theorem sigma_ext {ds : List ℕ} {n d : ℕ}
    {i j : Fin (n+1)} (v : {_v : Sol ds (n-i) // d ∣ i.val})
    (w : {_w : Sol ds (n-j) // d ∣ j.val}) (h : i=j) (hv : v.val.val=w.val.val) :
    (Sigma.mk i v : Σ i : Fin (n+1), {_v : Sol ds (n-i) // d ∣ i.val}) = Sigma.mk j w := by
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext hv))

private def split (d : ℕ) (ds : List ℕ) (n : ℕ) (hd : 0<d) :
    Sol (d::ds) n ≃ Σ i : Fin (n+1), {_v : Sol ds (n-i) // d ∣ i.val} where
  toFun := fun ⟨⟨x,v⟩,hx⟩ => by
    change d*x + mass ds v = n at hx
    exact ⟨⟨d*x,by omega⟩,⟨v,by dsimp; omega⟩,dvd_mul_right d x⟩
  invFun := fun ⟨i,⟨v,hv⟩,hi⟩ => by
    refine ⟨(i.val/d,v),?_⟩
    change d*(i.val/d)+mass ds v=n
    rw [Nat.mul_div_cancel' hi, hv]
    omega
  left_inv := by
    rintro ⟨⟨x,v⟩,hx⟩
    apply Subtype.ext
    change (d*x/d,v)=(x,v)
    rw [Nat.mul_div_cancel_left _ hd]
  right_inv := by
    rintro ⟨i,⟨v,hv⟩,hi⟩
    apply sigma_ext
    · exact Fin.ext (Nat.mul_div_cancel' hi)
    · rfl

theorem sol_finite (ds : List ℕ) (hd : ∀ d∈ds, 0<d) (n : ℕ) : Finite (Sol ds n) := by
  induction ds generalizing n with
  | nil => change Finite {v : Unit // 0=n}; infer_instance
  | cons d ds ih =>
    have (k : ℕ) : Finite (Sol ds k) := ih (fun _ h => hd _ (by simp [h])) k
    exact Finite.of_equiv _ (split d ds n (hd d (by simp))).symm

theorem card_sol (ds : List ℕ) (hd : ∀ d∈ds, 0<d) (n : ℕ) :
    Nat.card (Sol ds n) = ways ds n := by
  classical
  induction ds generalizing n with
  | nil =>
    change Nat.card {v : Unit // 0=n} = if n=0 then 1 else 0
    by_cases h : n=0
    · subst n; simp
    · simp [h,Ne.symm h]
  | cons d ds ih =>
    have hp : ∀ k∈ds, 0<k := fun _ h => hd _ (by simp [h])
    have (k : ℕ) : Finite (Sol ds k) := sol_finite ds hp k
    rw [Nat.card_congr (split d ds n (hd d (by simp))),Nat.card_sigma]
    change _ = ∑ i ∈ Finset.range (n+1), if d ∣ i then ways ds (n-i) else 0
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hm
    have hlt : i<n+1 := Finset.mem_range.mp hm
    simp only [dif_pos hlt]
    by_cases hi : d ∣ i
    · simp [hi,ih hp]
    · simp [hi]

end KaprekarWeights

namespace KaprekarFamilies
open KaprekarHistogram KaprekarWeights

abbrev S := [9,2,2,2,2,2]
abbrev D := [9,2,2,6]
abbrev E := [2,2,2]

def symmetric : Coords S → Hist
  | (z,a,b,c,d,e,()) =>
    ![1+a,z+1+b,z+1+c,z+d,z+1+e,z+1+e,z+d,z+1+c,z+1+b,1+a+z]

def symInverse (h : Hist) : Coords S :=
  let z := h 9-h 0
  (z,h 0-1,h 1-z-1,h 2-z-1,h 3-z,h 4-z-1,())

theorem sym_inverse (v : Coords S) : symInverse (symmetric v) = v := by
  obtain ⟨z,a,b,c,d,e,⟨⟩⟩ := v
  simp [symInverse,symmetric]
  have hr (i : ℕ) : z+1+i-z-1=i := by omega
  rw [hr,hr,hr]

def ex1 : Coords E → Hist
  | (c,d,e,()) => ![0,0,c+2,d+1,e+1,e+1,d+2,c,1,0]
def ex2 : Coords E → Hist
  | (b,d,e,()) => ![1,b,0,d+1,e+2,e+1,d+2,0,b+1,0]
def ex3 : Coords E → Hist
  | (b,c,d,()) => ![1,b,c+2,d+1,0,0,d+1,c+1,b+2,0]

def exceptional (v : Fin 3 × Coords E) : Hist := ![ex1,ex2,ex3] v.1 v.2

def exInverse (h : Hist) : Fin 3 × Coords E :=
  if h 0=0 then (0,h 2-2,h 3-1,h 4-1,())
  else if h 2=0 then (1,h 1,h 3-1,h 4-2,()) else (2,h 1,h 2-2,h 3-1,())

theorem ex_inverse (v : Fin 3 × Coords E) : exInverse (exceptional v) = v := by
  obtain ⟨i,a,b,c,⟨⟩⟩ := v
  fin_cases i
  · change ((0:Fin 3),a+2-2,b+1-1,c+1-1,())=(0,a,b,c,())
    simp
  · change ((1:Fin 3),a,b+1-1,c+2-2,())=(1,a,b,c,())
    simp
  · change ((2:Fin 3),a,b+2-2,c+1-1,())=(2,a,b,c,())
    simp

def matched (h : Hist) : Prop := h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5

theorem sym_matched (v : Coords S) : matched (symmetric v) := by
  obtain ⟨z,a,b,c,d,e,⟨⟩⟩ := v
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem ex_unmatched (v : Fin 3 × Coords E) : ¬ matched (exceptional v) := by
  obtain ⟨i,a,b,c,⟨⟩⟩ := v
  intro hm
  have h := hm.1
  fin_cases i
  · change 0=1 at h; omega
  · change a=a+1 at h; omega
  · change a=a+2 at h; omega

def diagonal : Coords S → Prop
  | (_,_,b,c,_,e,()) => b=c ∧ c=e

def diagEquiv (n : ℕ) :
    {v : Sol S n // diagonal v.val} ≃ Sol D n where
  toFun := fun ⟨⟨v,hv⟩,hg⟩ => by
    obtain ⟨z,a,b,c,d,e,⟨⟩⟩ := v
    obtain ⟨rfl,rfl⟩ := hg
    refine ⟨(z,a,d,b,()),?_⟩
    simp only [mass] at hv ⊢
    omega
  invFun := fun ⟨v,hv⟩ => by
    obtain ⟨z,a,d,b,⟨⟩⟩ := v
    refine ⟨⟨(z,a,b,b,d,b,()),?_⟩,⟨rfl,rfl⟩⟩
    simp only [mass] at hv ⊢
    omega
  left_inv := by
    rintro ⟨⟨⟨z,a,b,c,d,e,⟨⟩⟩,hv⟩,h⟩
    obtain ⟨rfl,rfl⟩ := h
    rfl
  right_inv := by
    rintro ⟨⟨z,a,d,b,⟨⟩⟩,hv⟩
    rfl

end KaprekarFamilies


namespace KaprekarFamilies
open KaprekarHistogram KaprekarWeights

def coordsAt (ds : List ℕ) (n : ℕ) := {v : Coords ds // 8+mass ds v=n}
def shiftedWays (ds : List ℕ) (n : ℕ) := if 8≤n then ways ds (n-8) else 0

private def positiveEquiv (ds : List ℕ) (n : ℕ) (h : 8≤n) : coordsAt ds n ≃ Sol ds (n-8) :=
  Equiv.subtypeEquivRight fun v => by omega

theorem coords_finite (ds : List ℕ) (hd : ∀ d∈ds, 0<d) (n : ℕ) : Finite (coordsAt ds n) := by
  by_cases hn : 8≤n
  · have : Finite (Sol ds (n-8)) := sol_finite ds hd _
    exact Finite.of_equiv _ (positiveEquiv ds n hn).symm
  · have : IsEmpty (coordsAt ds n) := ⟨fun ⟨_,hv⟩ => by omega⟩
    infer_instance

theorem coords_card (ds : List ℕ) (hd : ∀ d∈ds, 0<d) (n : ℕ) :
    Nat.card (coordsAt ds n) = shiftedWays ds n := by
  by_cases hn : 8≤n
  · rw [Nat.card_congr (positiveEquiv ds n hn),card_sol ds hd,shiftedWays,if_pos hn]
  · have : IsEmpty (coordsAt ds n) := ⟨fun ⟨_,hv⟩ => by omega⟩
    simp [shiftedWays,hn]

abbrev SymParam (n : ℕ) := {v : coordsAt S n // ¬ diagonal v.val}
abbrev ExParam (n : ℕ) := Fin 3 × coordsAt E n

private def symParam (n : ℕ) (v : SymParam n) := symmetric v.val.val
private def exParam (n : ℕ) (v : ExParam n) := exceptional (v.1,v.2.val)

/-- The four parametrized rows at their exact width; both containments are required. -/
def ClassifiedAt (n : ℕ) := ∀ h : Hist, HistRaw n h ↔
  (∃ v : SymParam n, symParam n v=h) ∨ (∃ v : ExParam n, exParam n v=h)

private noncomputable def repImage {α β : Type} (f : α → β) (p : β → Prop)
    (hinj : Function.Injective f) (cover : ∀ b, p b ↔ ∃ a, f a=b) : α ≃ Subtype p :=
  Equiv.ofBijective (fun a => ⟨f a,(cover _).mpr ⟨a,rfl⟩⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h),fun b => by
      obtain ⟨a,ha⟩ := (cover b.val).mp b.prop
      exact ⟨a,Subtype.ext ha⟩⟩

private noncomputable def symImages (n : ℕ) (hc : ClassifiedAt n) :
    SymParam n ≃ {h // HistRaw n h ∧ matched h} := by
  apply repImage (symParam n)
  · intro v w he
    have hd := congrArg symInverse he
    apply Subtype.ext
    apply Subtype.ext
    simpa only [symParam,sym_inverse] using hd
  · intro h
    constructor
    · rintro ⟨hr,hm⟩
      rcases (hc h).mp hr with hs | ⟨v,rfl⟩
      · exact hs
      · exact (ex_unmatched _ hm).elim
    · rintro ⟨v,rfl⟩
      exact ⟨(hc _).mpr (Or.inl ⟨v,rfl⟩),sym_matched _⟩

private noncomputable def exImages (n : ℕ) (hc : ClassifiedAt n) :
    ExParam n ≃ {h // HistRaw n h ∧ ¬ matched h} := by
  apply repImage (exParam n)
  · rintro ⟨i,v⟩ ⟨j,w⟩ he
    have hd := congrArg exInverse he
    simp only [exParam,ex_inverse] at hd
    have hi : i=j := congrArg Prod.fst hd
    have hv : v.val=w.val := congrArg Prod.snd hd
    exact Prod.ext hi (Subtype.ext hv)
  · intro h
    constructor
    · rintro ⟨hr,hm⟩
      rcases (hc h).mp hr with ⟨v,rfl⟩ | he
      · exact (hm (sym_matched _)).elim
      · exact he
    · rintro ⟨v,rfl⟩
      exact ⟨(hc _).mpr (Or.inr ⟨v,rfl⟩),ex_unmatched _⟩

private theorem diagCard (n : ℕ) :
    Nat.card {v : coordsAt S n // diagonal v.val} = shiftedWays D n := by
  by_cases hn : 8≤n
  · let eqv := positiveEquiv S n hn
    have e : {v : coordsAt S n // diagonal v.val} ≃ {v : Sol S (n-8) // diagonal v.val} :=
      eqv.subtypeEquiv (fun _ => Iff.rfl)
    rw [Nat.card_congr e,Nat.card_congr (diagEquiv _),card_sol _ (by decide),shiftedWays,if_pos hn]
  · have : IsEmpty {v : coordsAt S n // diagonal v.val} := ⟨fun ⟨⟨_,hv⟩,_⟩ => by omega⟩
    simp [shiftedWays,hn]

theorem classified_counts (n : ℕ) (hc : ClassifiedAt n) :
    (Nat.card {h // inDomain h ∧ HistRaw n h ∧ matched h} + shiftedWays D n = shiftedWays S n) ∧
    Nat.card {h // inDomain h ∧ HistRaw n h ∧ ¬ matched h} = 3*shiftedWays E n := by
  classical
  rw [← restricted_count,← restricted_count,← Nat.card_congr (symImages n hc),← Nat.card_congr (exImages n hc)]
  constructor
  · have hf := coords_finite S (by decide) n
    have e := Equiv.sumCompl (fun v : coordsAt S n => diagonal v.val)
    rw [← diagCard, ← coords_card S (by decide), Nat.add_comm,← Nat.card_sum,Nat.card_congr e]
  · rw [Nat.card_prod,coords_card E (by decide)]
    simp

end KaprekarFamilies


namespace KaprekarFamilies
open KaprekarWeights KaprekarHistogram

def width (h : Hist) := ∑ i, h i

def z9 (h : Hist) : ℤ := (h 9 : ℤ) - h 0

def offsets (h : Hist) (a b c d : ℤ) : Prop :=
  (h 8 : ℤ)-h 1=a ∧ (h 7 : ℤ)-h 2=b ∧ (h 6 : ℤ)-h 3=c ∧ (h 5 : ℤ)-h 4=d

def rowX (h : Hist) : Prop :=
  offsets h 0 0 0 0 ∧ 1≤h 0 ∧ 0≤z9 h ∧ z9 h < h 1 ∧ z9 h < h 2 ∧
  z9 h ≤ h 3 ∧ z9 h < h 4 ∧ ¬ (h 1=h 2 ∧ h 2=h 4)

def rowY₁ (h : Hist) : Prop :=
  offsets h 1 (-2) 1 0 ∧ h 0=0 ∧ h 1=0 ∧ z9 h=0 ∧ 2≤h 2 ∧ 1≤h 3 ∧ 1≤h 4

def rowY₂ (h : Hist) : Prop :=
  offsets h 1 0 1 (-1) ∧ h 0=1 ∧ h 2=0 ∧ z9 h=(-1) ∧ 1≤h 3 ∧ 2≤h 4

def rowY₃ (h : Hist) : Prop :=
  offsets h 2 (-1) 0 0 ∧ h 0=1 ∧ h 4=0 ∧ z9 h=(-1) ∧ 2≤h 2 ∧ 1≤h 3

def rows (h : Hist) : Prop := rowX h ∨ rowY₁ h ∨ rowY₂ h ∨ rowY₃ h

private theorem width_expand (h : Hist) :
    width h = h 0+h 1+h 2+h 3+h 4+h 5+h 6+h 7+h 8+h 9 := by
  simp only [width, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change h 0+(h 1+(h 2+(h 3+(h 4+(h 5+(h 6+(h 7+(h 8+h 9)))))))) = _
  omega

private theorem sym_width (v : Coords S) : width (symmetric v) = 8+mass S v := by
  obtain ⟨z,a,b,c,d,e,⟨⟩⟩ := v
  rw [width_expand]
  change (1+a)+(z+1+b)+(z+1+c)+(z+d)+(z+1+e)+(z+1+e)+(z+d)+(z+1+c)+(z+1+b)+(1+a+z) = _
  simp only [mass]
  omega

private theorem ex_width (v : Fin 3 × Coords E) : width (exceptional v) = 8+mass E v.2 := by
  obtain ⟨i,a,b,c,⟨⟩⟩ := v
  rw [width_expand]
  fin_cases i
  · change 0+0+(a+2)+(b+1)+(c+1)+(c+1)+(b+2)+a+1+0 = 8+(2*a+(2*b+(2*c+0))) ; omega
  · change 1+a+0+(b+1)+(c+2)+(c+1)+(b+2)+0+(a+1)+0 = 8+(2*a+(2*b+(2*c+0))) ; omega
  · change 1+a+(b+2)+(c+1)+0+0+(c+1)+(b+1)+(a+2)+0 = 8+(2*a+(2*b+(2*c+0))) ; omega

private theorem image_symmetric (h : Hist) : rowX h ↔ ∃ v : Coords S, ¬diagonal v ∧ symmetric v=h := by
  constructor
  · intro hm
    simp only [rowX,offsets,z9] at hm
    let Z := h 9-h 0
    have hZ : (Z:ℤ)=(h 9:ℤ)-h 0 := by dsimp [Z]; omega
    refine ⟨(Z,(h 0-1),(h 1-Z-1),(h 2-Z-1),(h 3-Z),(h 4-Z-1),()),?_ , ?_⟩
    · change ¬(h 1-Z-1=h 2-Z-1 ∧ h 2-Z-1=h 4-Z-1)
      omega
    · funext i
      fin_cases i
      · change 1+(h 0-1) = h 0; omega
      · change Z+1+(h 1-Z-1) = h 1; omega
      · change Z+1+(h 2-Z-1) = h 2; omega
      · change Z+(h 3-Z) = h 3; omega
      · change Z+1+(h 4-Z-1) = h 4; omega
      · change Z+1+(h 4-Z-1) = h 5; omega
      · change Z+(h 3-Z) = h 6; omega
      · change Z+1+(h 2-Z-1) = h 7; omega
      · change Z+1+(h 1-Z-1) = h 8; omega
      · change 1+(h 0-1)+Z = h 9; omega
  · rintro ⟨⟨z,a,b,c,d,e,⟨⟩⟩,hd, rfl⟩
    change ¬(b=c ∧ c=e) at hd
    change (((z+1+b:ℕ):ℤ)-(z+1+b:ℕ)=(0) ∧
      ((z+1+c:ℕ):ℤ)-(z+1+c:ℕ)=(0) ∧
      ((z+d:ℕ):ℤ)-(z+d:ℕ)=(0) ∧
      ((z+1+e:ℕ):ℤ)-(z+1+e:ℕ)=(0)) ∧
      1≤1+a ∧
      0≤((1+a+z:ℕ):ℤ)-(1+a:ℕ) ∧
      ((1+a+z:ℕ):ℤ)-(1+a:ℕ)<(z+1+b:ℕ) ∧
      ((1+a+z:ℕ):ℤ)-(1+a:ℕ)<(z+1+c:ℕ) ∧
      ((1+a+z:ℕ):ℤ)-(1+a:ℕ)≤(z+d:ℕ) ∧
      ((1+a+z:ℕ):ℤ)-(1+a:ℕ)<(z+1+e:ℕ) ∧
      ¬(z+1+b=z+1+c ∧
      z+1+c=z+1+e)
    omega

private theorem image_ex1 (h : Hist) : rowY₁ h ↔ ∃ v : Coords E, ex1 v=h := by
  constructor
  · intro hm
    simp only [rowY₁,offsets,z9] at hm
    refine ⟨((h 2-2),(h 3-1),(h 4-1),()),?_⟩
    funext i
    fin_cases i
    · change 0 = h 0; omega
    · change 0 = h 1; omega
    · change (h 2-2)+2 = h 2; omega
    · change (h 3-1)+1 = h 3; omega
    · change (h 4-1)+1 = h 4; omega
    · change (h 4-1)+1 = h 5; omega
    · change (h 3-1)+2 = h 6; omega
    · change (h 2-2) = h 7; omega
    · change 1 = h 8; omega
    · change 0 = h 9; omega
  · rintro ⟨⟨a,b,c,⟨⟩⟩,rfl⟩
    change (((1:ℕ):ℤ)-(0:ℕ)=(1) ∧
      ((a:ℕ):ℤ)-(a+2:ℕ)=(-2) ∧
      ((b+2:ℕ):ℤ)-(b+1:ℕ)=(1) ∧
      ((c+1:ℕ):ℤ)-(c+1:ℕ)=(0)) ∧
      0=0 ∧
      0=0 ∧
      ((0:ℕ):ℤ)-(0:ℕ)=0 ∧
      2≤a+2 ∧
      1≤b+1 ∧
      1≤c+1
    omega

private theorem image_ex2 (h : Hist) : rowY₂ h ↔ ∃ v : Coords E, ex2 v=h := by
  constructor
  · intro hm
    simp only [rowY₂,offsets,z9] at hm
    refine ⟨((h 1),(h 3-1),(h 4-2),()),?_⟩
    funext i
    fin_cases i
    · change 1 = h 0; omega
    · change (h 1) = h 1; omega
    · change 0 = h 2; omega
    · change (h 3-1)+1 = h 3; omega
    · change (h 4-2)+2 = h 4; omega
    · change (h 4-2)+1 = h 5; omega
    · change (h 3-1)+2 = h 6; omega
    · change 0 = h 7; omega
    · change (h 1)+1 = h 8; omega
    · change 0 = h 9; omega
  · rintro ⟨⟨a,b,c,⟨⟩⟩,rfl⟩
    change (((a+1:ℕ):ℤ)-(a:ℕ)=(1) ∧
      ((0:ℕ):ℤ)-(0:ℕ)=(0) ∧
      ((b+2:ℕ):ℤ)-(b+1:ℕ)=(1) ∧
      ((c+1:ℕ):ℤ)-(c+2:ℕ)=(-1)) ∧
      1=1 ∧
      0=0 ∧
      ((0:ℕ):ℤ)-(1:ℕ)=(-1) ∧
      1≤b+1 ∧
      2≤c+2
    omega

private theorem image_ex3 (h : Hist) : rowY₃ h ↔ ∃ v : Coords E, ex3 v=h := by
  constructor
  · intro hm
    simp only [rowY₃,offsets,z9] at hm
    refine ⟨((h 1),(h 2-2),(h 3-1),()),?_⟩
    funext i
    fin_cases i
    · change 1 = h 0; omega
    · change (h 1) = h 1; omega
    · change (h 2-2)+2 = h 2; omega
    · change (h 3-1)+1 = h 3; omega
    · change 0 = h 4; omega
    · change 0 = h 5; omega
    · change (h 3-1)+1 = h 6; omega
    · change (h 2-2)+1 = h 7; omega
    · change (h 1)+2 = h 8; omega
    · change 0 = h 9; omega
  · rintro ⟨⟨a,b,c,⟨⟩⟩,rfl⟩
    change (((a+2:ℕ):ℤ)-(a:ℕ)=(2) ∧
      ((b+1:ℕ):ℤ)-(b+2:ℕ)=(-1) ∧
      ((c+1:ℕ):ℤ)-(c+1:ℕ)=(0) ∧
      ((0:ℕ):ℤ)-(0:ℕ)=(0)) ∧
      1=1 ∧
      0=0 ∧
      ((0:ℕ):ℤ)-(1:ℕ)=(-1) ∧
      2≤b+2 ∧
      1≤c+1
    omega

private theorem images (h : Hist) : rows h ↔
    (∃ v : Coords S, ¬diagonal v ∧ symmetric v=h) ∨
    (∃ v : Fin 3 × Coords E, exceptional v=h) := by
  rw [rows,image_symmetric,image_ex1,image_ex2,image_ex3]
  apply or_congr_right
  constructor
  · rintro (⟨v,he⟩ | ⟨v,he⟩ | ⟨v,he⟩)
    · exact ⟨(0,v),he⟩
    · exact ⟨(1,v),he⟩
    · exact ⟨(2,v),he⟩
  · rintro ⟨⟨i,v⟩,he⟩
    fin_cases i
    · exact Or.inl ⟨v,he⟩
    · exact Or.inr (Or.inl ⟨v,he⟩)
    · exact Or.inr (Or.inr ⟨v,he⟩)

theorem classified_of_chambers {n : ℕ}
    (hyp : ∀ h : Hist, HistRaw n h ↔ width h=n ∧ rows h) : ClassifiedAt n := by
  intro h
  rw [hyp h,images h]
  constructor
  · rintro ⟨hw,⟨v,hd,rfl⟩ | ⟨⟨i,v⟩,rfl⟩⟩
    · exact Or.inl ⟨⟨⟨v,(sym_width v).symm.trans hw⟩,hd⟩,rfl⟩
    · exact Or.inr ⟨⟨i,⟨v,(ex_width (i,v)).symm.trans hw⟩⟩,rfl⟩
  · rintro (⟨⟨⟨v,hw⟩,hd⟩,rfl⟩ | ⟨⟨i,⟨v,hw⟩⟩,rfl⟩)
    · exact ⟨(sym_width v).trans hw,Or.inl ⟨v,hd,rfl⟩⟩
    · exact ⟨(ex_width (i,v)).trans hw,Or.inr ⟨(i,v),rfl⟩⟩

theorem chamber_counts (n : ℕ) (hyp : ∀ h : Hist, HistRaw n h ↔ width h=n ∧ rows h) :
    (Nat.card {h // inDomain h ∧ HistRaw n h ∧ matched h} + shiftedWays D n = shiftedWays S n) ∧
    Nat.card {h // inDomain h ∧ HistRaw n h ∧ ¬matched h} = 3*shiftedWays E n :=
  classified_counts n (classified_of_chambers hyp)

end KaprekarFamilies

namespace KaprekarFamilies

/- The all-width exhaustion of the four displayed sets of six-integer chambers implies
both of Wu’s registered formulas. Kauers and Koutschan constructed and counted the X and
Y cycle words in 2023. The separate exact integer-set certificate proves exhaustion. -/
set_option maxHeartbeats 2000000 in
theorem registered_of_four_rows
    (chambers : ∀ n (h : Fin 10 → ℕ),
      KaprekarHistogram.HistRaw n h ↔ width h=n ∧ rows h) :
    type_of% @OMA.S_oeis_a164735.main := by
  apply OMA.R_oeis_a164735_R1.main
  · intro n; exact (chamber_counts n (chambers n)).1
  · intro n; exact (chamber_counts n (chambers n)).2

end KaprekarFamilies
