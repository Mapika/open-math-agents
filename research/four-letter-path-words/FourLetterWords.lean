import OMAStatements.S_oeis_a177316
import Mathlib

/-! STATUS: KNOWN
A direct proof of Peter Bala's binomial sum for R. H. Hardin's four-letter
path words, OEIS A177316. The stated identity and its connections to Apéry
numbers already appear in the entries A177316 and A352653.

The source count is partitioned by starting side, endpoint letter and number
of crossings of the central edge in a given direction. Recursing on the
endpoint gives four equations, together with the empty and singleton
boundary cases. Products of multichoose coefficients satisfy those
equations: the inner letters determine the runs and the outer letters may
occupy the available gaps. Reflecting the four symbols exchanges the starting
sides. Summing the two possible endpoint sides gives a square at each index.

Paper, including the telescoping proof for the neighboring Apéry numbers:
https://github.com/Mapika/open-math-agents/tree/9ddb91844c134d3b7056cb389f5f7f17aad314fe/research/four-letter-path-words
-/

namespace FourLetterRuns

open OMA.S_oeis_a177316
noncomputable section
open scoped Classical

private abbrev Letter := Fin 4

private def sumWords : ℕ → (List Letter → ℕ) → ℕ
  | 0, f => f []
  | n+1, f => ∑ e : Letter, sumWords n (fun l => f (e::l))

private theorem sumWords_ext {n} {f g : List Letter → ℕ}
    (h : ∀ l, l.length = n → f l = g l) : sumWords n f = sumWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply Finset.sum_congr rfl
    intro e _
    apply ih
    intro l hl
    exact h (e::l) (by simp [hl])

private theorem sumWords_add (n) (f g : List Letter → ℕ) :
    sumWords n (fun l => f l + g l) = sumWords n f + sumWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp [sumWords, ih, Finset.sum_add_distrib]

private theorem sumWords_zero (n) : sumWords n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumWords, ih]

private theorem sumWords_nil (n v) :
    sumWords n (fun l => if l = [] then v else 0) = if n = 0 then v else 0 := by
  cases n with
  | zero => simp [sumWords]
  | succ n => simp [sumWords, sumWords_zero]

private def leftStart : List Letter → Prop
  | [] => False
  | [a] => a.val < 2
  | _::b::l => leftStart (b::l)

private def crosses : List Letter → ℕ
  | [] | [_] => 0
  | a::b::l => crosses (b::l) + if a = 1 ∧ b = 2 then 1 else 0

private def balanced (a b c d : ℕ) (l : List Letter) : Prop :=
  l.count 0 = a ∧ l.count 1 = b ∧ l.count 2 = c ∧ l.count 3 = d

private def score (a b c d k : ℕ) (l : List Letter) : ℕ :=
  if balanced a b c d l ∧ leftStart l ∧ adjOk l ∧ crosses l = k then 1 else 0

private def weight (a b c d k : ℕ) (e : Letter) (l : List Letter) : ℕ :=
  if l.head? = some e then score a b c d k l else 0

/-- Count nonempty paths read from their terminal letter back to their left-side start. -/
def cnt (a b c d k : ℕ) (e : Fin 4) : ℕ :=
  sumWords (a+b+c+d) (weight a b c d k e)

private theorem head_sum (n a b c d k) (e : Letter) :
    sumWords (n+1) (weight a b c d k e) =
      sumWords n (fun l => score a b c d k (e::l)) := by
  rw [sumWords, Finset.sum_eq_single e]
  · simp [weight]
  · intro j _ hj
    simp [weight,hj,sumWords_zero]
  · simp

private theorem count_zero (a b c d k) (e : Letter)
    (h : ∀ l : List Letter, l.head? = some e → balanced a b c d l → False) :
    cnt a b c d k e = 0 := by
  rw [cnt, ← sumWords_zero (a+b+c+d)]
  apply sumWords_ext
  intro l _
  simp only [weight,score]
  split_ifs <;> grind

theorem cnt0_zero (b c d k) : cnt 0 b c d k 0 = 0 := by
  apply count_zero; rintro (_|⟨x,l⟩) hx h <;> simp_all [balanced]
theorem cnt1_zero (a c d k) : cnt a 0 c d k 1 = 0 := by
  apply count_zero; rintro (_|⟨x,l⟩) hx h <;> simp_all [balanced]
theorem cnt2_zero (a b d k) : cnt a b 0 d k 2 = 0 := by
  apply count_zero; rintro (_|⟨x,l⟩) hx h <;> simp_all [balanced]
theorem cnt3_zero (a b c k) : cnt a b c 0 k 3 = 0 := by
  apply count_zero; rintro (_|⟨x,l⟩) hx h <;> simp_all [balanced]

private theorem step0 (a b c d k) (l : List Letter) :
    score (a+1) b c d k (0::l) = (if l=[] then (if a+b+c+d=0 ∧ k=0 then 1 else 0) else 0) + weight a b c d k 0 l + weight a b c d k 1 l := by
  cases l with
  | nil =>
    simp [score,weight,balanced,leftStart,adjOk,crosses]
    split_ifs <;> omega
  | cons j l =>
    fin_cases j <;> norm_num [score,weight,balanced,leftStart,adjOk,crosses,Fin.ext_iff,Nat.dist,List.cons_ne_nil]

theorem cnt0 (a b c d k) :
    cnt (a+1) b c d k 0 = (if a+b+c+d=0 ∧ k=0 then 1 else 0) + cnt a b c d k 0 + cnt a b c d k 1 := by
  unfold cnt
  rw [show (a+1)+b+c+d = a+b+c+d+1 by omega, head_sum]
  simp only [step0, sumWords_add, sumWords_nil]
  split_ifs <;> omega

private theorem step1 (a b c d k) (l : List Letter) :
    score a (b+1) c d k (1::l) = (if l=[] then (if a+b+c+d=0 ∧ k=0 then 1 else 0) else 0) + weight a b c d k 0 l + weight a b c d k 1 l + (if k=0 then 0 else weight a b c d (k-1) 2 l) := by
  cases l with
  | nil =>
    simp [score,weight,balanced,leftStart,adjOk,crosses]
    split_ifs <;> omega
  | cons j l =>
    cases k <;> fin_cases j <;> norm_num [score,weight,balanced,leftStart,adjOk,crosses,Fin.ext_iff,Nat.dist,List.cons_ne_nil]

theorem cnt1 (a b c d k) :
    cnt a (b+1) c d k 1 = (if a+b+c+d=0 ∧ k=0 then 1 else 0) + cnt a b c d k 0 + cnt a b c d k 1 + (if k=0 then 0 else cnt a b c d (k-1) 2) := by
  unfold cnt
  rw [show a+(b+1)+c+d = a+b+c+d+1 by omega, head_sum]
  by_cases hk : k=0 <;> simp only [step1, hk, if_true, if_false, add_zero, sumWords_add, sumWords_nil]
  all_goals split_ifs <;> omega

private theorem step2 (a b c d k) (l : List Letter) :
    score a b (c+1) d k (2::l) = weight a b c d k 1 l + weight a b c d k 2 l + weight a b c d k 3 l := by
  cases l with
  | nil =>
    simp [score,weight,balanced,leftStart,adjOk,crosses]
  | cons j l =>
    fin_cases j <;> norm_num [score,weight,balanced,leftStart,adjOk,crosses,Fin.ext_iff,Nat.dist]

theorem cnt2 (a b c d k) :
    cnt a b (c+1) d k 2 = cnt a b c d k 1 + cnt a b c d k 2 + cnt a b c d k 3 := by
  unfold cnt
  rw [show a+b+(c+1)+d = a+b+c+d+1 by omega, head_sum]
  simp only [step2, sumWords_add]

private theorem step3 (a b c d k) (l : List Letter) :
    score a b c (d+1) k (3::l) = weight a b c d k 2 l + weight a b c d k 3 l := by
  cases l with
  | nil =>
    simp [score,weight,balanced,leftStart,adjOk,crosses]
  | cons j l =>
    fin_cases j <;> norm_num [score,weight,balanced,leftStart,adjOk,crosses,Fin.ext_iff,Nat.dist]

theorem cnt3 (a b c d k) :
    cnt a b c (d+1) k 3 = cnt a b c d k 2 + cnt a b c d k 3 := by
  unfold cnt
  rw [show a+b+c+(d+1) = a+b+c+d+1 by omega, head_sum]
  simp only [step3, sumWords_add]

private theorem sumWords_functions (n : ℕ) (f : List Letter → ℕ) :
    sumWords n f = ∑ t : Fin n → Letter, f (List.ofFn t) := by
  induction n generalizing f with
  | zero => simp [sumWords]
  | succ n ih =>
    rw [sumWords]
    simp_rw [ih]
    rw [← Fintype.sum_prod_type (fun p : Letter × (Fin n → Letter) => f (p.1::List.ofFn p.2))]
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ => Letter))
    intro ⟨e,t⟩
    exact congrArg f (List.ofFn_cons e t).symm

private theorem countsOk_iff (n : ℕ) (l : List Letter) (hl : l.length=4*n) :
    countsOk n l ↔ balanced n n n n l := by
  let v : List.Vector Letter (4*n) := ⟨l,hl⟩
  have card (e : Letter) : ((Finset.univ : Finset (Fin (4*n))).filter
      (fun i => l.getD i 0 = e)).card = l.count e := by
    let idx : Finset ℕ := do
      let i ← (Finset.univ : Finset (Fin (4*n)))
      pure i.val
    have he : idx = (Finset.univ : Finset (Fin (4*n))).map Fin.valEmbedding := by
      ext x
      simp [idx]
      exact ⟨fun ⟨i,hi⟩ => hi ▸ i.isLt, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    change (idx.filter (fun i => l.getD i 0 = e)).card = _
    rw [he,Finset.filter_map,Finset.card_map]
    trans ((Finset.univ : Finset (Fin (4*n))).filter (fun i => v.get i = e)).card
    · apply congrArg Finset.card
      apply Finset.filter_congr
      intro i _
      change l.getD i.val 0 = e ↔ v.get i = e
      rw [List.getD_eq_getElem l 0 (by simp [hl])]
      rfl
    · exact Fin.card_filter_univ_eq_vector_get_eq_count e v
  simp only [countsOk,hl,true_and,card,balanced]
  constructor
  · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ i; fin_cases i <;> assumption

private def good (n : ℕ) (l : List Letter) := balanced n n n n l ∧ adjOk l

private theorem source_all (n : ℕ) :
    a177316 n = sumWords (4*n) (fun l => if good n l then 1 else 0) := by
  rw [a177316,Finset.card_filter,sumWords_functions]
  apply Finset.sum_congr rfl
  intro f _
  rw [← List.ofFn_eq_map, countsOk_iff n _ (List.length_ofFn)]
  by_cases h : balanced n n n n (List.ofFn f) ∧ adjOk (List.ofFn f) <;> simp [good,h]

private abbrev flip : Letter → Letter := Fin.rev
private theorem counts_flip (e : Letter) (l : List Letter) :
    (l.map flip).count e = l.count (flip e) := by
  simpa using List.count_map_of_injective l flip Fin.rev_injective (flip e)

private theorem flip_balanced (n) (l : List Letter) :
    balanced n n n n (l.map flip) ↔ balanced n n n n l := by
  simp only [balanced, counts_flip]
  change (l.count 3=n ∧ l.count 2=n ∧ l.count 1=n ∧ l.count 0=n) ↔ _
  tauto

private theorem flip_adj : ∀ l : List Letter, adjOk (l.map flip) ↔ adjOk l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a::b::l => by
    have d : Nat.dist (flip a).val (flip b).val = Nat.dist a.val b.val := by
      fin_cases a <;> fin_cases b <;> decide
    simpa only [List.map_cons, adjOk, d] using and_congr_right
      (fun _ : Nat.dist a.val b.val ≤ 1 => flip_adj (b::l))

private theorem flip_left : ∀ l : List Letter, l ≠ [] → (leftStart (l.map flip) ↔ ¬leftStart l)
  | [] => by simp
  | [a] => by intro _; simp only [List.map_cons,List.map_nil,leftStart, Fin.val_rev]; omega
  | a::b::l => by intro _; exact flip_left (b::l) (by simp)

private theorem sumWords_flip (n : ℕ) (f : List Letter → ℕ) :
    sumWords n (fun l => f (l.map flip)) = sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumWords,sumWords]
    calc
      _ = ∑ e : Letter, sumWords n (fun l => f (flip e :: l)) := by
        apply Finset.sum_congr rfl; intro e _
        exact ih (fun l => f (flip e :: l))
      _ = _ := Equiv.sum_comp (Fin.revPerm : Equiv.Perm Letter) (fun e => sumWords n (fun l => f (e::l)))

private def leftWeight (n : ℕ) (l : List Letter) : ℕ :=
  if good n l ∧ leftStart l then 1 else 0

private theorem source_left (m) : a177316 (m+1) =
    2 * sumWords (4*(m+1)) (leftWeight (m+1)) := by
  rw [source_all, two_mul]
  nth_rw 2 [← sumWords_flip _ (leftWeight (m+1))]
  rw [← sumWords_add]
  apply sumWords_ext
  intro l hl
  have hn : l ≠ [] := by rintro rfl; simp at hl
  have hg : good (m+1) (l.map flip) ↔ good (m+1) l := and_congr (flip_balanced ..) (flip_adj _)
  simp only [leftWeight,hg,flip_left l hn]
  by_cases g : good (m+1) l <;> by_cases h : leftStart l <;> simp [g,h]

private theorem crosses_bound : ∀ l : List Letter, crosses l ≤ l.count 1
  | [] => by simp [crosses]
  | [a] => by simp [crosses]
  | a::b::l => by
    have h := crosses_bound (b::l)
    rw [crosses,List.count_cons]
    by_cases ha : a = 1 <;> by_cases hb : b = 2 <;> simp [ha,hb] at * <;> omega

private theorem sumWords_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → List Letter → ℕ) :
    (∑ i ∈ s, sumWords n (f i)) = sumWords n (fun l => ∑ i ∈ s, f i l) := by
  induction s using Finset.induction_on with
  | empty => simp [sumWords_zero]
  | insert a s h ih => simp [h, sumWords_add, ih]

theorem source_count (m : ℕ) :
    a177316 (m+1) = 2 * ∑ k ∈ Finset.range (m+2), ∑ e : Fin 4,
      cnt (m+1) (m+1) (m+1) (m+1) k e := by
  rw [source_left]
  congr 1
  simp only [cnt]
  simp_rw [sumWords_sum]
  rw [show 4*(m+1) = m+1+(m+1)+(m+1)+(m+1) by omega]
  apply sumWords_ext; intro l hl
  cases l with
  | nil => simp at hl
  | cons j l =>
    simp only [weight, List.head?_cons, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    by_cases hg : good (m+1) (j::l) ∧ leftStart (j::l)
    · have hb := crosses_bound (j::l)
      have hc := hg.1.1.2.1
      have hx : crosses (j::l) ∈ Finset.range (m+2) := Finset.mem_range.mpr (by omega)
      simp only [leftWeight, score, hg.1, hg.1.1, hg.2, hg.1.2, true_and,if_true]
      simp [hx]
    · have bad : ¬(balanced (m+1) (m+1) (m+1) (m+1) (j::l) ∧
          leftStart (j::l) ∧ adjOk (j::l)) := by unfold good at hg; tauto
      simp only [leftWeight, if_neg hg, score]
      symm
      apply Finset.sum_eq_zero
      intro i _
      split_ifs <;> tauto

end
end FourLetterRuns

namespace FourLetterRuns

/-- Allocate the inner letters to runs, then the outer letters to allowed slots. -/
def K (r t a b : ℕ) : ℕ :=
  if r ≤ b then Nat.multichoose r (b-r) * Nat.multichoose (b-r+t) a else 0

theorem K_inner (r t a b : ℕ) :
    K (r+1) t a (b+1) = K (r+1) (t+1) a b + K r t a b := by
  by_cases h : r ≤ b
  · obtain ⟨k,rfl⟩ : ∃ k, b = r+k := ⟨b-r,by omega⟩
    cases k with
    | zero => simp [K]
    | succ k =>
      have h₁ : r+1 ≤ r+(k+1) := by omega
      simp only [K,if_pos (show r+1 ≤ r+(k+1)+1 by omega),if_pos h₁,
        if_pos (show r ≤ r+(k+1) by omega)]
      rw [show r+(k+1)+1-(r+1)=k+1 by omega,show r+(k+1)-(r+1)=k by omega,
        show r+(k+1)-r=k+1 by omega,show k+(t+1)=k+1+t by omega,
        Nat.multichoose_succ_succ r k]
      ring
  · simp [K, show ¬ r+1 ≤ b+1 by omega,show ¬ r+1 ≤ b by omega,h]

theorem K_outer (r t a b : ℕ) :
    K r (t+1) (a+1) b = K r t (a+1) b + K r (t+1) a b := by
  by_cases h : r ≤ b
  · simp only [K,if_pos h,←Nat.add_assoc]
    rw [Nat.multichoose_succ_succ (b-r+t) a]
    ring
  · simp [K,h]

theorem K_outer_zero (r t b : ℕ) : K r (t+1) 0 b = K r t 0 b := by simp [K]
theorem K_inner_zero (r t a : ℕ) : K (r+1) t a 0 = 0 := by simp [K]

theorem K_start_outer (a b : ℕ) : K 0 1 a b = if b=0 then 1 else 0 := by
  cases b with
  | zero => simp [K,Nat.multichoose_eq]
  | succ b => simp [K,Nat.multichoose_zero_succ]

theorem K_start_empty (a b : ℕ) : K 0 0 a b = if a=0 ∧ b=0 then 1 else 0 := by
  cases a <;> cases b <;> simp [K,Nat.multichoose_zero_succ]

end FourLetterRuns

namespace FourLetterRuns

abbrev Counts := ℕ → ℕ → ℕ → ℕ → ℕ → Fin 4 → ℕ

structure EndpointRules (F : Counts) : Prop where
  z0 : ∀ B C D k, F 0 B C D k 0 = 0
  z1 : ∀ A C D k, F A 0 C D k 1 = 0
  z2 : ∀ A B D k, F A B 0 D k 2 = 0
  z3 : ∀ A B C k, F A B C 0 k 3 = 0
  s0 : ∀ A B C D k, F (A+1) B C D k 0 =
    (if A+B+C+D=0 ∧ k=0 then 1 else 0) + F A B C D k 0 + F A B C D k 1
  s1 : ∀ A B C D k, F A (B+1) C D k 1 =
    (if A+B+C+D=0 ∧ k=0 then 1 else 0) + F A B C D k 0 + F A B C D k 1 +
    (if k=0 then 0 else F A B C D (k-1) 2)
  s2 : ∀ A B C D k, F A B (C+1) D k 2 = F A B C D k 1 + F A B C D k 2 + F A B C D k 3
  s3 : ∀ A B C D k, F A B C (D+1) k 3 = F A B C D k 2 + F A B C D k 3

theorem EndpointRules.unique {F G : Counts} (f : EndpointRules F) (g : EndpointRules G) : F = G := by
  funext A B C D k e
  generalize eq : A+B+C+D=n
  induction n using Nat.strong_induction_on generalizing A B C D k e with
  | h n ih =>
    have prev {a b c d : ℕ} (h : a+b+c+d < n) (k : ℕ) (e : Fin 4) :
        F a b c d k e = G a b c d k e := ih _ h a b c d k e rfl
    fin_cases e
    · change F A B C D k 0 = G A B C D k 0
      cases A with
      | zero => rw [f.z0,g.z0]
      | succ a => rw [f.s0,g.s0,prev (by omega : a+B+C+D < n) k 0,prev (by omega : a+B+C+D < n) k 1]
    · change F A B C D k 1 = G A B C D k 1
      cases B with
      | zero => rw [f.z1,g.z1]
      | succ b =>
        rw [f.s1,g.s1,prev (by omega : A+b+C+D < n) k 0,prev (by omega : A+b+C+D < n) k 1,
          prev (by omega : A+b+C+D < n) (k-1) 2]
    · change F A B C D k 2 = G A B C D k 2
      cases C with
      | zero => rw [f.z2,g.z2]
      | succ c =>
        rw [f.s2,g.s2,prev (by omega : A+B+c+D < n) k 1,prev (by omega : A+B+c+D < n) k 2,
          prev (by omega : A+B+c+D < n) k 3]
    · change F A B C D k 3 = G A B C D k 3
      cases D with
      | zero => rw [f.z3,g.z3]
      | succ d => rw [f.s3,g.s3,prev (by omega : A+B+C+d < n) k 2,prev (by omega : A+B+C+d < n) k 3]

end FourLetterRuns

namespace FourLetterRuns

/-- The contribution of both terminal letters of the left part, with at least
one inner letter on that side. -/
private def leftBoth (a b c d k : ℕ) := K (k+1) 2 a b * K k 0 d c
private def rightBoth (a b c d k : ℕ) := K (k+1) 1 a b * K (k+1) 1 d c
private def pureStart (b c d k : ℕ) := if b+c+d+k=0 then 1 else 0

/-- Each factor describes one side of the alternating sequence of runs.
The transition from letter 2 to letter 1 (in the zero-based alphabet) has
occurred k times. The extra term accounts for a word made solely of zeros. -/
private def model (a b c d k : ℕ) : Fin 4 → ℕ := ![
  a.casesOn 0 (fun x => leftBoth x b c d k + pureStart b c d k),
  K (k+1) 1 a b * K k 0 d c,
  K (k+1) 1 a b * K (k+1) 0 d c,
  d.casesOn 0 (fun x => rightBoth a b c x k)]

private theorem left_sum (a b c d k : ℕ) :
    model a b c d k 0 + model a b c d k 1 =
      leftBoth a b c d k + (if a = 0 then 0 else pureStart b c d k) := by
  cases a with
  | zero =>
    change 0 + K (k+1) 1 0 b * K k 0 d c = leftBoth 0 b c d k + 0
    rw [leftBoth,K_outer_zero (k+1) 1 b]; omega
  | succ a =>
    change leftBoth a b c d k + pureStart b c d k + K (k+1) 1 (a+1) b * K k 0 d c =
      leftBoth (a+1) b c d k + pureStart b c d k
    rw [leftBoth,leftBoth,K_outer (k+1) 1 a b]; ring

private theorem right_sum (a b c d k : ℕ) :
    model a b c d k 2 + model a b c d k 3 = rightBoth a b c d k := by
  cases d with
  | zero =>
    change K (k+1) 1 a b * K (k+1) 0 0 c + 0 = rightBoth a b c 0 k
    rw [rightBoth,K_outer_zero (k+1) 0 c]; omega
  | succ d =>
    change K (k+1) 1 a b * K (k+1) 0 (d+1) c + rightBoth a b c d k =
      rightBoth a b c (d+1) k
    rw [rightBoth,rightBoth,K_outer (k+1) 0 d c]; ring

private theorem pure_split (a b c d k : ℕ) :
    pureStart b c d k = (if a+b+c+d=0 ∧ k=0 then 1 else 0) +
      (if a=0 then 0 else pureStart b c d k) := by
  simp only [pureStart]; split_ifs <;> omega

private theorem model_rules : EndpointRules model := by
  constructor
  · intro b c d k; rfl
  · intro a c d k
    change K (k+1) 1 a 0 * K k 0 d c = 0
    rw [K_inner_zero,zero_mul]
  · intro a b d k
    change K (k+1) 1 a b * K (k+1) 0 d 0 = 0
    rw [K_inner_zero,mul_zero]
  · intro a b c k; rfl
  · intro a b c d k
    change leftBoth a b c d k + pureStart b c d k = _
    rw [Nat.add_assoc,left_sum]
    have h := pure_split a b c d k
    omega
  · intro a b c d k
    change K (k+1) 1 a (b+1) * K k 0 d c = _
    rw [Nat.add_assoc (if a+b+c+d=0 ∧ k=0 then 1 else 0),left_sum,K_inner,add_mul]
    change leftBoth a b c d k + K k 1 a b * K k 0 d c = _
    have hs := pure_split a b c d k
    cases k with
    | zero =>
      simp only [if_true,add_zero,K_start_outer,K_start_empty]
      have hh : (if b=0 then 1 else 0) * (if d=0 ∧ c=0 then 1 else 0) = pureStart b c d 0 := by
        simp only [pureStart]; split_ifs <;> omega
      rw [hh]
      simp only [and_true] at hs ⊢
      omega
    | succ k =>
      have hp : pureStart b c d (k+1) = 0 := by simp [pureStart]
      simp only [Nat.add_one_ne_zero,if_false,Nat.add_one_sub_one] at *
      change _ = _ + (K (k+1) 1 a b * K (k+1) 0 d c)
      omega
  · intro a b c d k
    change K (k+1) 1 a b * K (k+1) 0 d (c+1) = _
    rw [Nat.add_assoc,right_sum,K_inner,mul_add]
    change rightBoth a b c d k + K (k+1) 1 a b * K k 0 d c = _
    change _ = K (k+1) 1 a b * K k 0 d c + rightBoth a b c d k
    omega
  · intro a b c d k
    change rightBoth a b c d k = _
    exact (right_sum a b c d k).symm

theorem endpoint_sum_of_rules {F : Counts} (hF : EndpointRules F) (m k : ℕ) :
    (∑ e : Fin 4, F (m+1) (m+1) (m+1) (m+1) k e) =
      K (k+1) 2 (m+1) (m+1) * K k 0 (m+1) (m+1) + (K (k+1) 1 (m+1) (m+1))^2 := by
  rw [hF.unique model_rules]
  have hh := left_sum (m+1) (m+1) (m+1) (m+1) k
  simp [pureStart] at hh
  rw [Fin.sum_univ_four,hh,Nat.add_assoc,right_sum,leftBoth,rightBoth,pow_two]

end FourLetterRuns

namespace FourLetterRuns

/-- The one-sided count when the alphabet has n+1 copies of each letter. -/
def u (m j : ℕ) := m.choose j * (m+1+j).choose j
def z (m j : ℕ) := (m+1).choose j * (m+j).choose j

theorem z_zero (m : ℕ) : z m 0 = u m 0 := by simp [z,u]

theorem z_succ (m j : ℕ) : z m (j+1) = u m j + u m (j+1) := by
  let q := m+1+j
  have s : (m+1) * m.choose j = (m+1).choose (j+1) * (j+1) :=
    Nat.add_one_mul_choose_eq m j
  have d : q.choose (j+1) * (j+1) = q.choose j * (m+1) := by
    rw [Nat.choose_succ_right_eq,show q-j=m+1 by dsimp [q]; omega]
  have e : m.choose j * q.choose (j+1) = (m+1).choose (j+1) * q.choose j := by
    apply Nat.eq_of_mul_eq_mul_right ((show 0 < j+1 by omega))
    calc
      _ = (m.choose j) * (q.choose (j+1) * (j+1)) := by ring
      _ = (q.choose j) * ((m+1) * m.choose j) := by rw [d]; ring
      _ = _ := by rw [s]; ring
  have e' := e
  rw [Nat.choose_succ_succ'] at e'
  unfold z u
  rw [show m + (j+1) = q by dsimp [q]; omega]
  change (m+1).choose (j+1) * q.choose (j+1) =
    m.choose j * q.choose j + m.choose (j+1) * (q+1).choose (j+1)
  rw [Nat.choose_succ_succ' m j, Nat.choose_succ_succ' q j]
  nlinarith only [e']

theorem square_count (m : ℕ) :
    (∑ j ∈ Finset.range (m+2), (m+1).choose j ^ 2 * ((m+1+j-1).choose j) ^ 2) =
      2 * (∑ j ∈ Finset.range (m+1), (u m j)^2) +
      2 * (∑ j ∈ Finset.range m, u m j * u m (j+1)) := by
  have he : u m (m+1) = 0 := by simp [u]
  have eraseLeft : (∑ j ∈ Finset.range (m+1), u m (j+1)^2) + (u m 0)^2 =
      (∑ j ∈ Finset.range (m+1), u m j^2) := by
    calc
      _ = ∑ j ∈ Finset.range (m+2), u m j^2 := (Finset.sum_range_succ' _ _).symm
      _ = _ := by rw [Finset.sum_range_succ]; simp [he]
  have cross : (∑ j ∈ Finset.range (m+1), u m j * u m (j+1)) =
      ∑ j ∈ Finset.range m, u m j * u m (j+1) := by rw [Finset.sum_range_succ]; simp [he]
  have terms (j : ℕ) : (m+1).choose j ^ 2 * ((m+1+j-1).choose j)^2 = z m j ^ 2 := by
    rw [show m+1+j-1=m+j by omega]; simp only [z,mul_pow]
  simp_rw [terms]
  rw [Finset.sum_range_succ',z_zero]
  simp_rw [z_succ,add_sq]
  simp only [Finset.sum_add_distrib, mul_assoc, ←Finset.mul_sum, cross]
  omega
end FourLetterRuns

namespace FourLetterRuns

private theorem diagK (m k j t : ℕ) (h : k+j=m) :
    K (k+1) t (m+1) (m+1) = m.choose j * (m+j+t).choose (m+1) := by
  simp only [K, if_pos (show k+1 ≤ m+1 by omega), show m+1-(k+1)=j by omega, Nat.multichoose_eq]
  rw [show k+1+j-1=m by omega,show j+t+(m+1)-1=m+j+t by omega]

private theorem ri (m k j : ℕ) (h : k+j=m) : K (k+1) 1 (m+1) (m+1) = u m j := by
  rw [diagK _ _ _ _ h]
  unfold u
  rw [show m+j+1=m+1+j by omega]
  rw [Nat.choose_symm_of_eq_add (show m+1+j=m+1+j by rfl)]

private theorem lePart (m k j : ℕ) (h : k+j=m) :
    K (k+1) 2 (m+1) (m+1) * K k 0 (m+1) (m+1) = u m j*u m (j+1) := by
  cases k with
  | zero =>
    have : j=m := by omega
    subst j
    simp [K_start_empty,u]
  | succ k =>
    rw [diagK _ _ j _ h, diagK _ _ (j+1) 0 (by omega)]
    unfold u
    rw [show m+j+2=m+1+(j+1) by omega,show m+(j+1)+0=m+1+j by omega]
    rw [Nat.choose_symm_of_eq_add (show m+1+(j+1)=m+1+(j+1) by rfl),
        Nat.choose_symm_of_eq_add (show m+1+j=m+1+j by rfl)]
    ring

def endpoint (n k : ℕ) :=
    K (k+1) 2 n n * K k 0 n n + (K (k+1) 1 n n)^2

theorem endpoint_total (m N : ℕ) (hN : m+1 ≤ N) :
    2 * (∑ k ∈ Finset.range N, endpoint (m+1) k) =
      ∑ j ∈ Finset.range (m+2), (m+1).choose j ^ 2 * ((m+1+j-1).choose j) ^ 2 := by
  have trim : (∑ k ∈ Finset.range (m+1), endpoint (m+1) k) =
      ∑ k ∈ Finset.range N, endpoint (m+1) k := by
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono hN)
    · intro k hk
      obtain ⟨_,hn⟩ := Finset.mem_sdiff.mp hk
      simp only [Finset.mem_range,not_lt] at hn
      simp [endpoint,K,show ¬ (k+1 ≤ m+1) by omega]
    · simp
  rw [←trim,square_count,←Finset.sum_range_reflect _ (m+1)]
  simp only [Nat.add_sub_cancel]
  have re (j : ℕ) (hj : j ∈ Finset.range (m+1)) :
      endpoint (m+1) (m-j) = u m j*u m (j+1)+(u m j)^2 := by
    have h : m-j+j=m := by have := Finset.mem_range.mp hj; omega
    exact congrArg₂ (·+·) (lePart _ _ _ h) (congrArg (·^2) (ri _ _ _ h))
  rw [Finset.sum_congr rfl re,Finset.sum_add_distrib]
  have hc : (∑ j ∈ Finset.range (m+1), u m j*u m (j+1)) =
        ∑ j ∈ Finset.range m, u m j*u m (j+1) := by
    rw [Finset.sum_range_succ]; simp [u]
  rw [hc]
  ring
end FourLetterRuns

namespace FourLetterRuns
open OMA.S_oeis_a177316

theorem zero_count : a177316 0 = 1 := by
  classical
  simp [a177316,countsOk,adjOk]
end FourLetterRuns

namespace FourLetterRuns
open OMA.S_oeis_a177316

theorem finish (rules : EndpointRules cnt) (h : ∀ m : ℕ, a177316 (m+1) = 2 * ∑ k ∈ Finset.range (m+2),
    ∑ e : Fin 4, cnt (m+1) (m+1) (m+1) (m+1) k e) : type_of% @OMA.S_oeis_a177316.main := by
  intro n
  cases n with
  | zero => simp [zero_count]
  | succ m =>
    rw [h]
    calc
      _ = 2*(∑ k ∈ Finset.range (m+2), endpoint (m+1) k) := by
        congr 1
        exact Finset.sum_congr rfl (fun k _ => endpoint_sum_of_rules rules m k)
      _ = _ := endpoint_total m (m+2) (by omega)
end FourLetterRuns

theorem OMA.solution : type_of% @OMA.S_oeis_a177316.main :=
  FourLetterRuns.finish
    ⟨FourLetterRuns.cnt0_zero, FourLetterRuns.cnt1_zero, FourLetterRuns.cnt2_zero,
      FourLetterRuns.cnt3_zero, FourLetterRuns.cnt0, FourLetterRuns.cnt1,
      FourLetterRuns.cnt2, FourLetterRuns.cnt3⟩ FourLetterRuns.source_count
