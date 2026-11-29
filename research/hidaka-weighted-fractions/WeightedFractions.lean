import Mathlib

/-!
# Largest denominator for arbitrary prescribed Egyptian-fraction numerators
At target 1/q with any nonempty multiset of positive weights, the exact
maximum is attained by processing weights in descending order with the
last two interchanged. Pairwise distinct denominators attain the same
maximum except at q=1 with two unit weights, where there is no solution.
The unweighted comparison goes back to Curtiss and Soundararajan.
Hidaka's OEIS A398550 motivated the weighted ordering question. For the
separate A398550 source theorem, credit the earlier public Lean proof in
lefttosolve2/open-math-agents#78421 by simondev-yt-bot.
-/

namespace Hidaka
open Finset
/-- A decreasing list of positive summands cannot first overtake its comparator
without a strictly larger product at the overtaking index. -/
theorem first_overtake {x y : ℕ → ℝ} {k : ℕ}
    (hx : ∀ i < k, 0 < x i) (hy : ∀ i < k, 0 < y i)
    (hm : ∀ i, i+1<k → y (i+1) ≤ y i)
    (hs : ∀ j < k, 0 ≤ ∑ i ∈ range j, (x i-y i))
    (hk : (∑ i ∈ range k, (x i-y i)) < 0) :
    (∏ i ∈ range k, x i) < ∏ i ∈ range k, y i := by
  have prefixWeight : ∀ j, j+1≤k →
      (∑ i ∈ range (j+1), (x i-y i)/y i) ≤
        (∑ i ∈ range (j+1), (x i-y i))/y j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      have prev := ih (by omega)
      have p := hs (j+1) (by omega)
      have comp : (∑ i ∈ range (j+1), (x i-y i))/y j ≤
          (∑ i ∈ range (j+1), (x i-y i))/y (j+1) :=
        div_le_div_of_nonneg_left p (hy _ (by omega)) (hm j (by omega))
      rw [sum_range_succ, sum_range_succ (f := fun i => x i-y i), add_div]
      exact add_le_add (prev.trans comp) le_rfl
  cases k with
  | zero => simp at hk
  | succ j =>
    have neg := (prefixWeight j le_rfl).trans_lt (div_neg_of_neg_of_pos hk (hy j (by omega)))
    have logs : (∑ i ∈ range (j+1), (Real.log (x i)-Real.log (y i))) < 0 := by
      refine lt_of_le_of_lt (Finset.sum_le_sum (fun i hi => ?_)) neg
      have x0 := hx i (mem_range.mp hi)
      have y0 := hy i (mem_range.mp hi)
      rw [← Real.log_div x0.ne' y0.ne', sub_div, div_self y0.ne']
      exact Real.log_le_sub_one_of_pos (div_pos x0 y0)
    rw [sum_sub_distrib, sub_neg] at logs
    have lx := Real.log_prod (s := range (j+1)) (f := x) (fun i hi => (hx i (mem_range.mp hi)).ne')
    have ly := Real.log_prod (s := range (j+1)) (f := y) (fun i hi => (hy i (mem_range.mp hi)).ne')
    rw [← lx, ← ly] at logs
    exact (Real.log_lt_log_iff (Finset.prod_pos (fun i hi => hx i (mem_range.mp hi)))
       (Finset.prod_pos (fun i hi => hy i (mem_range.mp hi)))).mp logs

/-- Clearing denominators for any positive weighted prefix produces an integer. -/
theorem clear_prefix (b d : ℕ → ℕ) {k : ℕ} (hd : ∀ i < k, 0 < d i) :
    ∃ m : ℕ, (∑ i ∈ range k, (b i : ℝ)/d i) * (∏ i ∈ range k, (d i : ℝ)) = m := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m,h⟩ := ih (fun i hi => hd i (by omega))
    refine ⟨m*d k + b k*(∏ i ∈ range k, d i), ?_⟩
    have dk : (d k : ℝ) ≠ 0 := by exact_mod_cast (hd k (by omega)).ne'
    push_cast
    rw [sum_range_succ, prod_range_succ]
    field_simp [dk] at h ⊢ <;> nlinarith [h]

theorem residual_bound (b d : ℕ → ℕ) {k n : ℕ} (hd : ∀ i < k, 0 < d i)
    (h : (∑ i ∈ range k, (b i : ℝ)/d i) < n) :
    1/(∏ i ∈ range k, (d i : ℝ)) ≤ n - ∑ i ∈ range k, (b i : ℝ)/d i := by
  obtain ⟨m,hm⟩ := clear_prefix b d hd
  have p : (0:ℝ) < ∏ i ∈ range k, (d i : ℝ) := prod_pos (fun i hi => by exact_mod_cast hd i (mem_range.mp hi))
  have z := mul_lt_mul_of_pos_right h p
  rw [hm] at z
  have nz : m < n * ∏ i ∈ range k, d i := by exact_mod_cast z
  have nz' : m+1 ≤ n * ∏ i ∈ range k, d i := nz
  apply (div_le_iff₀ p).mpr
  have h' : (m:ℝ)+1 ≤ (n:ℝ) * ∏ i ∈ range k, (d i:ℝ) := by exact_mod_cast nz'
  nlinarith

end Hidaka

namespace Hidaka
open Finset
def denRec (q : ℕ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => q
  | j+1 => denRec q b j * (b j * denRec q b j + 1)

def trialDen (q : ℕ) (b : ℕ → ℕ) (j : ℕ) := b j * denRec q b j + 1

theorem den_pos {q : ℕ} (hq : 0 < q) (b : ℕ → ℕ) (j : ℕ) : 0 < denRec q b j := by
  induction j with
  | zero => exact hq
  | succ j ih => exact Nat.mul_pos ih (by omega)

theorem den_product (q : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    denRec q b j = q * ∏ i ∈ range j, trialDen q b i := by
  induction j with
  | zero => simp [denRec]
  | succ j ih => rw [denRec, prod_range_succ, ← mul_assoc, ← ih]; rfl

noncomputable def compareTerm (q : ℕ) (b : ℕ → ℕ) (j : ℕ) : ℝ := ((q * b j : ℕ) : ℝ) / trialDen q b j

theorem ref_sum {q : ℕ} (hq : 0 < q) (b : ℕ → ℕ) (j : ℕ) :
    1 - (∑ i ∈ range j, compareTerm q b i) = (q : ℝ)/denRec q b j := by
  induction j with
  | zero => simp [denRec, Nat.ne_of_gt hq]
  | succ j ih =>
    have pos : (0:ℝ) < denRec q b j := by exact_mod_cast den_pos hq b j
    have pos' : (0:ℝ) < b j * (denRec q b j : ℝ)+1 := by positivity
    rw [sum_range_succ, ← sub_sub, ih, compareTerm, trialDen, denRec]
    push_cast
    field_simp <;> ring

theorem prefix_domination {q K : ℕ} (b d : ℕ → ℕ) (hq : 0<q)
    (hw : ∀ i<K, 0 < b i) (hd : ∀ i<K, 0 < d i)
    (horder : ∀ i, i+1<K → (q*b (i+1):ℕ)/(d (i+1):ℝ) ≤ (q*b i:ℕ)/(d i:ℝ))
    (hproper : ∀ j≤K, (∑ i ∈ range j, ((q*b i : ℕ):ℝ)/d i) < 1) :
    ∀ j≤K, (∑ i ∈ range j, ((q*b i : ℕ):ℝ)/d i) ≤ ∑ i ∈ range j, compareTerm q b i := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_contra! fail
    let D := trialDen q b
    let B (i : ℕ) : ℝ := (q*b i : ℕ)
    have dp (i : ℕ) : 0 < D i := Nat.succ_pos _
    have bp {i} (hi : i<j) : 0 < B i := by dsimp [B]; exact_mod_cast Nat.mul_pos hq (hw i (by omega))
    have da {i} (hi : i<j) : (0:ℝ) < d i := by exact_mod_cast hd i (by omega)
    have dr (i) : (0:ℝ) < D i := by exact_mod_cast dp i
    have ltprod : (∏ i ∈ range j, B i/(D i:ℝ)) < ∏ i ∈ range j, B i/(d i:ℝ) := by
      apply first_overtake
      · intro i hi; exact div_pos (bp hi) (dr i)
      · intro i hi; exact div_pos (bp hi) (da hi)
      · intro i hi; exact horder i (by omega)
      · intro i hi; rw [sum_sub_distrib]; exact sub_nonneg.mpr (ih i hi (by omega))
      · rw [sum_sub_distrib]; exact sub_neg.mpr fail
    rw [prod_div_distrib, prod_div_distrib] at ltprod
    have prodb : 0 < ∏ i ∈ range j, B i := prod_pos (fun i hi => bp (mem_range.mp hi))
    have prodd : (0:ℝ) < ∏ i ∈ range j, (d i:ℝ) := prod_pos (fun i hi => da (mem_range.mp hi))
    have prodD : (0:ℝ) < ∏ i ∈ range j, (D i:ℝ) := prod_pos (fun i _ => dr i)
    have hlt : (∏ i ∈ range j, (d i:ℝ)) < ∏ i ∈ range j, (D i:ℝ) := by
      by_contra! h
      exact ltprod.not_ge (div_le_div_of_nonneg_left prodb.le prodD h)
    have gap := residual_bound (fun i => q*b i) d (fun i hi => hd i (hi.trans_le hj))
      (show (∑ i ∈ range j, ((q*b i : ℕ):ℝ)/d i) < (1:ℕ) by simpa using hproper j hj)
    have rr := ref_sum hq b j
    have eqD : (denRec q b j:ℝ) = q*(∏ i ∈ range j, (D i:ℝ)) := by exact_mod_cast den_product q b j
    rw [eqD] at rr
    have qp : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
    have e : (q:ℝ)/(q*(∏ i ∈ range j, (D i:ℝ))) = 1/(∏ i ∈ range j, (D i:ℝ)) := by field_simp
    have gg := one_div_lt_one_div_of_lt prodd hlt
    rw [e] at rr
    simp only [Nat.cast_one] at gap
    linarith

end Hidaka

namespace Hidaka

def step (w q : ℕ) := q*(w*q+1)
def score (q : ℕ) : List ℕ → ℕ
  | [] => q
  | [w] => w*q
  | w::v::ws => score (step w q) (v::ws)

def OptimalOrder : List ℕ → Prop
  | [] | [_] => True
  | [a,b] => a ≤ b
  | a::b::c::ws => (∀ w ∈ b::c::ws, w ≤ a) ∧ OptimalOrder (b::c::ws)

theorem step_monotone (w : ℕ) : Monotone (step w) := by
  intro x y h;unfold step;gcongr

theorem score_cons_nonempty {ws : List ℕ} (hne : ws ≠ []) (w q : ℕ) :
    score q (w::ws) = score (step w q) ws := by cases ws <;> simp_all [score]

theorem score_mono (ws : List ℕ) : Monotone (fun q => score q ws) := by
  induction ws with
  | nil => exact monotone_id
  | cons a ws ih =>
    cases ws with
    | nil => intro x y h;exact Nat.mul_le_mul_left _ h
    | cons b bs => exact ih.comp (step_monotone a)

theorem score_last (q z : ℕ) (ws : List ℕ) :
    score q (ws++[z]) = z*ws.foldl (fun x w => step w x) q := by
  induction ws generalizing q with
  | nil => rfl
  | cons a ws ih =>
    rw [List.cons_append,score_cons_nonempty (by simp)]
    exact ih _

theorem bubble {a q : ℕ} (pre post : List ℕ) (nonempty : post ≠ [])
    (h : ∀ b ∈ pre, b ≤ a) :
    score q (pre++a::post)  ≤  score q (a::pre++post) := by
  induction pre generalizing q with
  | nil => rfl
  | cons b pre ih =>
    have ba := h b (by simp)
    have aux := ih (q:=step b q) (fun w hw => h w (by simp [hw]))
    have more : pre++post ≠ [] := by simp [nonempty]
    simp only [List.cons_append] at *
    rw [score_cons_nonempty (by simp),score_cons_nonempty (by simp)]
    apply le_trans aux
    rw [score_cons_nonempty more,score_cons_nonempty more]
    apply score_mono
    unfold step
    nlinarith only [Nat.mul_le_mul_right (a*b*q^4) ba]

theorem preserve_advantage (ws : List ℕ) {a b x y : ℕ} (xy : x ≤ y) (xy' : a*x ≤ b*y) :
    a*ws.foldl (fun q w=>step w q) x  ≤  b*ws.foldl (fun q w=>step w q) y := by
  induction ws generalizing x y with
  | nil => exact xy'
  | cons w ws ih =>
    apply ih (step_monotone w xy)
    unfold step; rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul xy' (by gcongr)

theorem closing_swap {a b c q : ℕ} (ws : List ℕ) (b0 : 0 < b) (q0 : 0 < q) (c0 : 0 < c) (ba : b ≤ a) :
    score q (b::c::ws++[a])  ≤  score q (a::c::ws++[b]) := by
  by_cases eq : b=a
  · subst b;rfl
  have ab : 2 ≤ a*b := calc
    2 = 2*1 := by decide
    _  ≤  a*b := Nat.mul_le_mul (by omega) (by omega)
  have q1 : 1 ≤ q := q0
  have q2 : 1 ≤ q^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have low : 1 ≤ c*q := Nat.mul_pos c0 q0
  have br : 2  ≤  a*b*q^2 := by simpa using Nat.mul_le_mul ab q2
  have adv : a*step c (step b q)  ≤  b*step c (step a q) := by
    have iden : (b:ℤ)*(step c (step a q):ℤ) - (a:ℤ)*(step c (step b q):ℤ) =
        ((a:ℤ)-b)*q*(c*q*(a*b*(q:ℤ)^2-1)-1) := by unfold step;push_cast;ring
    have nonneg : 0  ≤  ((a:ℤ)-b)*q*(c*q*(a*b*(q:ℤ)^2-1)-1) := by
      have h1 : 1  ≤  (c:ℤ)*q := by exact_mod_cast low
      have h2 : 1  ≤  (a:ℤ)*b*q^2-1 := by exact_mod_cast (show (2:ℤ)  ≤  (a:ℤ)*b*q^2 by exact_mod_cast br) |> (by omega : 2  ≤  (a:ℤ)*b*q^2 → 1 ≤ (a:ℤ)*b*q^2-1)
      have h3 := mul_le_mul h1 h2 (by decide : (0:ℤ) ≤ 1) (by positivity)
      exact mul_nonneg (mul_nonneg (by exact_mod_cast (show (b:ℤ) ≤ a by exact_mod_cast ba) |> sub_nonneg.mpr) (by positivity)) (by omega)
    exact_mod_cast (show (a:ℤ)*(step c (step b q):ℤ)  ≤  b*(step c (step a q):ℤ) by omega)
  simp only [List.cons_append,score_cons_nonempty (List.cons_ne_nil _ _)]
  rw [score_cons_nonempty (by simp),score_cons_nonempty (by simp),score_last,score_last]
  apply preserve_advantage ws _ adv
  apply step_monotone
  unfold step;gcongr

theorem pull_front {a q : ℕ} (src : List ℕ) (hq : 0 < q) (len : 3 ≤ src.length)
    (pos : ∀ w ∈ src, 0 < w) (ha : a ∈ src) (maximal : ∀ w ∈ src, w ≤ a) :
    ∃ t, src.Perm (a::t) ∧ score q src ≤ score q (a::t) := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
  cases post with
  | cons v post =>
    refine ⟨pre++v::post,List.perm_middle, bubble pre _ (by simp) ?_⟩
    exact fun b hb => maximal b (by simp [hb])
  | nil =>
    cases pre with
    | nil => simp at len
    | cons b pre =>
      cases pre with
      | nil => simp at len
      | cons c ws =>
        refine ⟨c::ws++[b],?_,?_⟩
        · exact (List.perm_append_singleton a (b::c::ws)).trans
            ((List.perm_append_singleton b (c::ws)).symm.cons a)
        · exact closing_swap ws (pos b (by simp)) hq (pos c (by simp)) (maximal b (by simp))

theorem maximal_word {q : ℕ} {ws target : List ℕ} (hq : 0 < q) (pos : ∀ w ∈ ws, 0 < w)
    (perm : ws.Perm target) (order : OptimalOrder target) : score q ws ≤ score q target := by
  induction target generalizing ws q with
  | nil => have e := perm.eq_nil;subst ws;rfl
  | cons a ts ih =>
    cases ts with
    | nil => rw [perm.eq_singleton]
    | cons b rest =>
      cases rest with
      | nil =>
        cases ws with
        | nil => simp at perm
        | cons u us =>
          have hu := perm.mem_iff.mp (List.mem_cons_self : u∈u::us)
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
          rcases hu with rfl|rfl
          · rw [perm.cons_inv.eq_singleton]
          · have p := (perm.trans (List.Perm.swap _ _ _)).cons_inv
            rw [p.eq_singleton]
            change a * step u q ≤ u * step a q
            unfold step
            change a ≤ u at order
            nlinarith only [Nat.mul_le_mul_right q order]
      | cons c ts =>
        have hs : ∀ w ∈ ws, w ≤ a := by
          intro w hw
          rcases List.mem_cons.mp (perm.mem_iff.mp hw) with rfl|ht
          · rfl
          · exact order.1 w ht
        obtain ⟨t,pt,bt⟩ := pull_front ws hq (by rw [perm.length_eq];simp) pos
          (perm.mem_iff.mpr (by simp)) hs
        have tp : t.Perm (b::c::ts) := (pt.symm.trans perm).cons_inv
        have nt : t ≠ [] := by intro e;subst t;simp at tp
        have ht := ih (q:=step a q) (ws:=t) (by unfold step;positivity)
          (fun w hw => pos w (pt.mem_iff.mpr (by simp [hw]))) tp order.2
        apply bt.trans
        simpa only [score_cons_nonempty nt,score_cons_nonempty (List.cons_ne_nil _ _)] using ht
end Hidaka

namespace Hidaka

def swapLastTwo : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | [a,b] => [b,a]
  | a::b::c::ws => a :: swapLastTwo (b::c::ws)

theorem swap_perm (ws : List ℕ) : (swapLastTwo ws).Perm ws := by
  induction ws with
  | nil => exact .refl []
  | cons a ws ih =>
    cases ws with
    | nil => exact .refl [a]
    | cons b rest =>
      cases rest with
      | nil => exact .swap _ _ _
      | cons c cs => exact ih.cons a

theorem swap_order (ws : List ℕ) (sort : ws.Pairwise (· ≥ ·)) : OptimalOrder (swapLastTwo ws) := by
  induction ws with
  | nil => trivial
  | cons a ws ih =>
    cases ws with
    | nil => trivial
    | cons b rest =>
      cases rest with
      | nil => exact (List.pairwise_cons.mp sort).1 b (by simp)
      | cons c cs =>
        have pair := List.pairwise_cons.mp sort
        have len := (swap_perm (b::c::cs)).length_eq
        have lower (w) (mem : w ∈ swapLastTwo (b::c::cs)) : w ≤ a :=
          pair.1 w ((swap_perm (b::c::cs)).mem_iff.mp mem)
        obtain ord := ih pair.2
        change OptimalOrder (a::swapLastTwo (b::c::cs))
        generalize he : swapLastTwo (b::c::cs) = us at *
        cases us with
        | nil => simp at len
        | cons u us =>
          cases us with
          | nil => simp at len
          | cons v vs => exact ⟨lower,ord⟩

def best (ws : List ℕ) : List ℕ := swapLastTwo (ws.mergeSort (· ≥ ·))

theorem best_perm (ws : List ℕ) : (best ws).Perm ws := (swap_perm _).trans (List.mergeSort_perm _ _)

theorem best_order (ws : List ℕ) : OptimalOrder (best ws) :=
  swap_order _ (List.pairwise_mergeSort' (r:=(· ≥ ·)) ws)

theorem best_score (q : ℕ) (weights ws : List ℕ) (hq : 0 < q)
    (positive : ∀ w ∈ weights, 0 < w) (hp : ws.Perm weights) :
    score q ws ≤ score q (best weights) :=
  maximal_word hq (fun w hw => positive w (hp.mem_iff.mp hw)) (hp.trans (best_perm weights).symm) (best_order weights)
end Hidaka


namespace Hidaka

/-- Intermediate weights occur in their given order and the terminal weight is z. -/
def assignment (q : ℕ) (ws : List ℕ) (z : ℕ) : List (ℕ × ℕ) :=
  match ws with
  | [] => [(z,z*q)]
  | w :: more => (w,w*q+1) :: assignment (q*(w*q+1)) more z

theorem assignment_weights (q : ℕ) (ws : List ℕ) (z : ℕ) :
    (assignment q ws z).map Prod.fst = ws++[z] := by
  induction ws generalizing q with
  | nil => rfl
  | cons w ws ih => simp [assignment,ih]

theorem assignment_last (q : ℕ) (ws : List ℕ) (z : ℕ) :
    (assignment q ws z).getLast? = some (z,z*ws.foldl (fun x w => x*(w*x+1)) q) := by
  induction ws generalizing q with
  | nil => rfl
  | cons w ws ih =>
    rw [assignment,List.getLast?_cons,List.foldl_cons,ih];rfl

theorem assignment_ge {q z : ℕ} (hq : 0<q) (hz : 0<z) {ws : List ℕ}
    (hw : ∀ w ∈ ws, 0<w) : ∀ p ∈ assignment q ws z, q≤p.2 := by
  induction ws generalizing q with
  | nil => simpa [assignment] using Nat.le_mul_of_pos_left q hz
  | cons w ws ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · change q≤w*q+1; have :=Nat.le_mul_of_pos_left q (hw w (by simp)); omega
    · have hg := ih (q:=q*(w*q+1)) (by positivity) (fun v hv=>hw v (by simp [hv])) p h
      exact (Nat.le_mul_of_pos_right q (by positivity)).trans hg

theorem assignment_sum {q z : ℕ} (hq : 0<q) (hz : 0<z) {ws : List ℕ}
    (hw : ∀ w ∈ ws, 0<w) :
    ((assignment q ws z).map (fun p=>(p.1:ℚ)/p.2)).sum=1/(q:ℚ) := by
  induction ws generalizing q with
  | nil =>
    simp only [assignment,List.map_singleton,List.sum_singleton,Nat.cast_mul]
    field_simp
  | cons w ws ih =>
    have W:=hw w (by simp)
    simp only [assignment,List.map_cons,List.sum_cons]
    rw [ih (q:=q*(w*q+1)) (by positivity) (fun v hv=>hw v (by simp [hv]))]
    push_cast;field_simp

theorem assignment_sorted {q z : ℕ} (hq : 0<q) (hz : 0<z) {ws : List ℕ}
    (hw : ∀ w ∈ ws, 0<w) : (assignment q ws z).Pairwise (fun a b => a.2 ≤ b.2) := by
  induction ws generalizing q with
  | nil => simp [assignment]
  | cons w ws ih =>
    have hw' : ∀ v ∈ ws, 0<v := fun v hv=>hw v (by simp [hv])
    rw [assignment,List.pairwise_cons]
    refine ⟨fun p hp => ?_,ih (by positivity) hw'⟩
    exact (Nat.le_mul_of_pos_left _ hq).trans (assignment_ge (by positivity) hz hw' p hp)

/-- The terminal denominator can coincide with its predecessor only for the
two-weight representation of 1 with terminal numerator 1. -/
theorem assignment_strict_iff {q z : ℕ} (hq : 0<q) (hz : 0<z) {ws : List ℕ}
    (hw : ∀ w ∈ ws, 0<w) : (assignment q ws z).Pairwise (fun a b => a.2 < b.2) ↔
      q≠1 ∨ z≠1 ∨ ws.length≠1 := by
  induction ws generalizing q with
  | nil => simp [assignment]
  | cons w ws ih =>
    have W:=hw w (by simp)
    have hw' : ∀ v ∈ ws, 0<v := fun v hv=>hw v (by simp [hv])
    let d:=w*q+1
    have D : 1<d := by dsimp [d];nlinarith
    have Q : 1<q*d := by nlinarith [Nat.le_mul_of_pos_left d hq]
    have J := (ih (q:=q*d) (by omega) hw').2 (Or.inl (by omega))
    change ((w,d)::assignment (q*d) ws z).Pairwise _ ↔ _
    rw [List.pairwise_cons]
    cases ws with
    | nil =>
      simp only [assignment,List.mem_singleton,forall_eq,List.length_cons,List.length_nil,
        Nat.zero_add,ne_eq,not_true_eq_false,or_false] at *
      constructor
      · intro h
        by_contra! h'; obtain ⟨rfl,rfl⟩:=h';simp at h
      · intro b
        refine ⟨?_,J⟩
        have H : 1<z*q := by
          have u:=Nat.le_mul_of_pos_right z hq
          have v:=Nat.le_mul_of_pos_left q hz
          rcases b with b|b <;> omega
        calc
          d = 1*d := by simp
          _ < (z*q)*d := Nat.mul_lt_mul_of_pos_right H (by omega)
          _ = _ := Nat.mul_assoc _ _ _
    | cons v tail =>
      have V := hw' v (by simp)
      have K : d≤q*d := Nat.le_mul_of_pos_left _ hq
      have D2 : d < v*(q*d)+1 := by have :=Nat.le_mul_of_pos_left (q*d) V;omega
      simp only [List.length_cons,ne_eq,Nat.add_one_ne_zero,Nat.succ.injEq,
        not_false_eq_true,or_true,iff_true]
      refine ⟨fun p hp => ?_,J⟩
      rcases List.mem_cons.mp hp with rfl|H
      · exact D2
      · have pp := assignment_ge (q:=(q*d)*(v*(q*d)+1)) (by positivity) hz
            (fun a h=>hw' a (by simp [h])) p H
        exact D2.trans_le ((Nat.le_mul_of_pos_left _ (by omega : 0<q*d)).trans pp)

/-- Every prescribed order realizes its score, even with repeated weights. -/
theorem attain_ordered {q : ℕ} (hq : 0<q) (weights : List ℕ)
    (hne : weights≠[]) (hw : ∀ w ∈ weights, 0<w) :
    ∃ ps : List (ℕ×ℕ), ps.map Prod.fst=weights ∧
      (∀ p∈ps, 0<p.2) ∧ (ps.map (fun p => (p.1:ℚ)/p.2)).sum=1/(q:ℚ) ∧
      ps.Pairwise (fun a b=>a.2≤b.2) ∧ ∃ pair∈ps, pair.2=score q weights := by
  induction weights using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ws z ih =>
    have hz := hw z (by simp)
    have hp : ∀ w ∈ ws,0<w := fun w h=>hw w (by simp [h])
    refine ⟨assignment q ws z,assignment_weights ..,
      fun p h=>hq.trans_le (assignment_ge hq hz hp p h),assignment_sum hq hz hp,
      assignment_sorted hq hz hp,_, List.mem_of_getLast? (assignment_last q ws z),?_⟩
    exact (score_last q z ws).symm
end Hidaka

namespace Hidaka
open Finset
abbrev Entry := ℕ × ℕ
def term (p : Entry) : ℚ := (p.1:ℚ)/p.2

theorem denRec_fold (q : ℕ) (b : ℕ → ℕ) (k : ℕ) :
    denRec q b k = ((List.range k).map b).foldl (fun x w => step w x) q := by
  induction k with
  | zero => rfl
  | succ k ih => simp [denRec,List.range_succ,ih,step]

theorem map_nth (l : List Entry) (f : Entry → α) (k : ℕ → Entry)
    (h : ∀ i (hi : i<l.length), k i = l[i]) :
    (List.range l.length).map (fun i => f (k i)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp only [List.getElem_map,List.getElem_range]; rw [h i (by simpa using hi)]

theorem list_sum_indices (l : List Entry) (f : Entry → ℝ) (k : ℕ → Entry)
    (h : ∀ i (hi : i<l.length), k i = l[i]) :
    (∑ i ∈ range l.length, f (k i)) = (l.map f).sum := by
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
  congr 2
  funext i
  rw [h i i.isLt]

theorem sorted_reserve_bound {q : ℕ} (hq : 0<q) {ls : List Entry} {z : Entry}
    (wp : ∀ p∈ls, 0<p.1 ∧ 0<p.2) (zp : 0<z.1 ∧ 0<z.2)
    (hs : ls.Pairwise (fun a b => term b ≤ term a))
    (he : (ls.map term).sum + term z = 1/(q:ℚ)) :
    z.2 ≤ score q (ls.map Prod.fst ++ [z.1]) := by
  let kth (i : ℕ) : Entry := ls[i]?.getD (0,0)
  have kth_eq (i) (hi : i<ls.length) : kth i = ls[i] := by simp [kth,List.getElem?_eq_getElem hi]
  let b (i : ℕ) := (kth i).1
  let d (i : ℕ) := (kth i).2
  let Y (i : ℕ) : ℝ := ((q*b i:ℕ):ℝ)/d i
  have p (i) (hi : i<ls.length) : 0<b i ∧ 0<d i := by
    dsimp [b,d]; rw [kth_eq i hi]; exact wp _ (List.getElem_mem ..)
  have posq : (0:ℝ)<q := by exact_mod_cast hq
  have zz : (0:ℝ)<z.2 := by exact_mod_cast zp.2
  have zz' : (0:ℝ)<z.1 := by exact_mod_cast zp.1
  have Yeq (i : ℕ) : Y i = (q:ℝ)*(term (kth i):ℝ) := by simp [Y,b,d,term,mul_div_assoc]
  have realSum : (∑ i ∈ range ls.length, Y i) + (q:ℝ)*((z.1:ℝ)/z.2) = 1 := by
    simp only [Yeq, ← mul_sum]
    rw [list_sum_indices ls (fun p => (term p:ℝ)) kth kth_eq]
    have zreal : ((ls.map term).sum:ℝ) + (term z:ℝ) = 1/(q:ℝ) := by
      have lifted := congrArg (fun u : ℚ => (u:ℝ)) he
      simpa using lifted
    push_cast at zreal
    have scaledSum : (ls.map (fun p => (term p:ℝ))).sum + (z.1:ℝ)/z.2 = 1/(q:ℝ) := by
      simpa [List.map_map,Function.comp_def,term] using zreal
    rw [← mul_add, scaledSum]; field_simp
  have horder (i) (hi:i+1<ls.length) : Y (i+1) ≤ Y i := by
    rw [Yeq,Yeq,kth_eq _ hi,kth_eq i (by omega)]
    apply mul_le_mul_of_nonneg_left _ posq.le
    exact_mod_cast (List.pairwise_iff_getElem.mp hs i (i+1) (by omega) hi (by omega))
  have proper (j) (hj:j≤ls.length) : (∑ i ∈ range j, Y i) < 1 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := Y) (range_mono hj) (fun i hi _ => by
      dsimp [Y]; positivity)
    linarith [mul_pos posq (div_pos zz' zz)]
  have bound := prefix_domination b d hq (fun i hi => (p i hi).1) (fun i hi => (p i hi).2) horder proper ls.length le_rfl
  have ref := ref_sum hq b ls.length
  have gap : (q:ℝ)/denRec q b ls.length ≤ q*((z.1:ℝ)/z.2) := by
    change (∑ i ∈ range ls.length, Y i) ≤ _ at bound
    linarith
  have denpos : (0:ℝ) < denRec q b ls.length := by exact_mod_cast den_pos hq b ls.length
  rw [mul_div_assoc'] at gap
  have cross := (div_le_div_iff₀ denpos zz).mp gap
  have close : (z.2:ℝ) ≤ z.1*(denRec q b ls.length:ℝ) := by nlinarith [posq]
  rw [score_last,← map_nth ls Prod.fst kth kth_eq,← denRec_fold q b]
  exact_mod_cast close

theorem each_denominator_le {q : ℕ} (hq : 0<q) {ls : List Entry} {target : List ℕ}
    (wp : ∀ p∈ls, 0<p.1 ∧ 0<p.2) (hsum : (ls.map term).sum = 1/(q:ℚ))
    (hw : (ls.map Prod.fst).Perm target) (ho : OptimalOrder target) {z} (hz : z∈ls) :
    z.2 ≤ score q target := by
  let rel (a b : Entry) := decide (term b ≤ term a)
  let s := (ls.erase z).mergeSort rel
  have perm : s.Perm (ls.erase z) := List.mergeSort_perm .. 
  have joined : (s++[z]).Perm ls := by
    apply List.Perm.trans List.perm_append_comm
    exact (perm.cons z).trans (List.perm_cons_erase hz).symm
  have sorted : s.Pairwise (fun a b => term b ≤ term a) := by
    have t : ∀ a b c, rel a b = true → rel b c = true → rel a c = true := by
      simp only [rel,decide_eq_true_eq]; exact fun a b c h₁ h₂ => h₂.trans h₁
    have all : ∀ a b, (rel a b || rel b a) = true := by
      intro a b; simp [rel,le_total]
    simpa [s,rel] using List.pairwise_mergeSort t all (ls.erase z)
  have valid := fun p hp => wp p (joined.mem_iff.mp hp)
  have h := sorted_reserve_bound hq (ls:=s) (z:=z) (fun p hp => valid p (by simp [hp])) (wp z hz) sorted
    (by simpa using ((joined.map term).sum_eq.trans hsum))
  have wt : (s.map Prod.fst ++ [z.1]).Perm target := by simpa using (joined.map Prod.fst).trans hw
  exact h.trans (maximal_word hq (fun w h => by
    have : w ∈ ls.map Prod.fst := hw.mem_iff.mpr (wt.mem_iff.mp h)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp this
    exact (wp p hp).1) wt ho)

end Hidaka


namespace Hidaka

/-- The largest possible denominator over all representations of 1/q with
a prescribed nonempty multiset of positive integer numerators. -/
theorem maximum_denominator {q : ℕ} (hq : 0<q) (weights : List ℕ)
    (hne : weights ≠ []) (hw : ∀ w∈weights, 0<w) :
    IsGreatest {d : ℕ | ∃ xs : List (ℕ×ℕ), (xs.map Prod.fst).Perm weights ∧
      (∀ p∈xs, 0<p.2) ∧ (xs.map (fun p => (p.1:ℚ)/p.2)).sum = 1/(q:ℚ) ∧
      ∃ p∈xs, p.2=d} (score q (best weights)) := by
  have per := best_perm weights
  have pos := fun w (h : w∈best weights) => hw w (per.mem_iff.mp h)
  have ne : best weights ≠ [] := by intro e; rw [e] at per; exact hne (by simpa using per)
  constructor
  · obtain ⟨xs,seq,hp,hs,_,p,hp',closing⟩ := attain_ordered hq _ ne pos
    exact ⟨xs,seq ▸ per,hp,hs,p,hp',closing⟩
  · rintro d ⟨xs,seq,hp,hs,p,hp',rfl⟩
    apply each_denominator_le hq (ls:=xs) (target:=best weights) _ hs (seq.trans per.symm) (best_order _) hp'
    intro z hz
    exact ⟨hw _ (seq.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)),hp z hz⟩

end Hidaka


namespace Hidaka

theorem strict_order_attains {q : ℕ} (hq : 0<q) (weights : List ℕ)
    (hne : weights≠[]) (hw : ∀ w ∈ weights, 0<w) (order : OptimalOrder weights)
    (ok : q≠1 ∨ ¬weights.Perm [1,1]) :
    ∃ ps : List (ℕ×ℕ), ps.map Prod.fst=weights ∧
      (∀ p∈ps, 0<p.2) ∧ (ps.map (fun p => (p.1:ℚ)/p.2)).sum=1/(q:ℚ) ∧
      ps.Pairwise (fun a b=>a.2<b.2) ∧ ∃ pair∈ps, pair.2=score q weights := by
  induction weights using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ws z ih =>
    have hz := hw z (by simp)
    have hp : ∀ w ∈ ws,0<w := fun w h=>hw w (by simp [h])
    refine ⟨assignment q ws z,assignment_weights ..,
      fun p h=>hq.trans_le (assignment_ge hq hz hp p h),assignment_sum hq hz hp,
      (assignment_strict_iff hq hz hp).2 ?_,_,List.mem_of_getLast? (assignment_last q ws z),
      (score_last q z ws).symm⟩
    by_contra! bad
    obtain ⟨rfl,rfl,hs⟩:=bad
    have no := ok.resolve_left (by simp)
    cases ws with
    | nil => simp at hs
    | cons a ws =>
      cases ws with
      | cons b bs => simp at hs
      | nil =>
        change a≤1 at order
        have : 0<a := hp a (by simp)
        obtain rfl : a=1 := by omega
        exact no (List.Perm.refl _)

theorem distinct_attainment {q : ℕ} (hq : 0<q) (weights : List ℕ)
    (hne : weights≠[]) (hw : ∀ w ∈ weights, 0<w) (ok : q≠1 ∨ ¬weights.Perm [1,1]) :
    ∃ ps : List (ℕ×ℕ), (ps.map Prod.fst).Perm weights ∧
      (∀ p∈ps,0<p.2) ∧ (ps.map (fun p => (p.1:ℚ)/p.2)).sum=1/(q:ℚ) ∧
      ps.Pairwise (fun a b=>a.2<b.2) ∧ ∃ pair∈ps, pair.2=score q (best weights) := by
  have P:=best_perm weights
  obtain ⟨ps,eq,rest⟩ := strict_order_attains hq (best weights)
    (by intro h; rw [h] at P;exact hne P.symm.eq_nil)
    (fun w h=>hw w (P.mem_iff.mp h)) (best_order weights)
    (ok.imp_right (fun h hp=>h (P.symm.trans hp)))
  exact ⟨ps,eq ▸ P,rest⟩

private theorem two_ones {d e : ℕ} (hd : 0<d) (he : 0<e)
    (h : 1/(d:ℚ)+1/(e:ℚ)=1) : d=2 ∧ e=2 := by
  have D : (d:ℚ)≠0 := by positivity
  have E : (e:ℚ)≠0 := by positivity
  field_simp [D,E] at h
  have eq : e+d=d*e := by exact_mod_cast h
  have d1 : 1<d := by
    by_contra! H
    have h : d=1 := by omega
    simp [h] at eq
  have e1 : 1<e := by
    by_contra! H
    have h : e=1 := by omega
    simp [h] at eq
  have prod_eq : (d-1)*(e-1)=1 := by
    have u:=Nat.sub_add_cancel (by omega : 1≤d)
    have v:=Nat.sub_add_cancel (by omega : 1≤e)
    nlinarith
  have := Nat.le_mul_of_pos_right (d-1) (show 0<e-1 by omega)
  have := Nat.le_mul_of_pos_left (e-1) (show 0<d-1 by omega)
  omega

theorem exceptional_denominators (ps : List (ℕ×ℕ)) (hw : (ps.map Prod.fst).Perm [1,1])
    (hd : ∀ p∈ps,0<p.2) (h : (ps.map (fun p => (p.1:ℚ)/p.2)).sum=1) :
    ps.map Prod.snd = [2,2] := by
  have len := hw.length_eq
  simp only [List.length_map,List.length_cons,List.length_nil] at len
  rcases ps with _|⟨⟨a,d⟩,ps⟩
  · simp at len
  rcases ps with _|⟨⟨b,e⟩,ps⟩
  · simp at len
  rcases ps with _|⟨c,tail⟩
  · have am := hw.mem_iff.mp (show a∈List.map Prod.fst [(a,d),(b,e)] by simp)
    have bm := hw.mem_iff.mp (show b∈List.map Prod.fst [(a,d),(b,e)] by simp)
    simp at am bm
    subst a;subst b
    obtain ⟨rfl,rfl⟩ := two_ones (hd (1,d) (by simp)) (hd (1,e) (by simp)) (by simpa using h)
    rfl
  · simp at len
end Hidaka


namespace Hidaka

/-- All denominators appearing in any representation with the specified
weights, unit-fraction target and pairwise distinct positive denominators. -/
def distinctValues (q : ℕ) (weights : List ℕ) : Set ℕ :=
  {d | ∃ ls : List Entry, (ls.map Prod.fst).Perm weights ∧
    (∀ p∈ls, 0<p.2) ∧ (ls.map term).sum=1/(q:ℚ) ∧
    (ls.map Prod.snd).Nodup ∧ ∃ p∈ls, p.2=d}

theorem distinct_maximum {q : ℕ} (hq : 0<q) (weights : List ℕ)
    (hne : weights≠[]) (hw : ∀ w∈weights, 0<w) (ok : q≠1 ∨ ¬weights.Perm [1,1]) :
    IsGreatest (distinctValues q weights) (score q (best weights)) := by
  constructor
  · obtain ⟨ls,pw,hp,hs,pair,hm⟩ := distinct_attainment hq weights hne hw ok
    exact ⟨ls,pw,hp,hs,List.pairwise_map.2 (pair.imp (fun h=>ne_of_lt h)),hm⟩
  · rintro d ⟨ls,pw,hp,hs,_,p,hm,rfl⟩
    apply each_denominator_le hq _ hs (pw.trans (best_perm weights).symm) (best_order weights) hm
    intro a ha
    exact ⟨hw _ (pw.mem_iff.mp (List.mem_map_of_mem ha)), hp _ ha⟩

theorem distinct_exception : distinctValues 1 [1,1] = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro d ⟨ls,pw,hp,hs,hn,hm⟩
  change (ls.map (fun p => (p.1:ℚ)/p.2)).sum=1/(1:ℚ) at hs
  have h:=exceptional_denominators ls pw hp (by simpa using hs)
  rw [h] at hn
  simp at hn

end Hidaka

#print axioms Hidaka.maximum_denominator
#print axioms Hidaka.distinct_maximum
#print axioms Hidaka.distinct_exception
