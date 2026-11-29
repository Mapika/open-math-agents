import OMAStatements.S_oeis_a139383
import OMAStatements.S_oeis_a261280

/-!
STATUS: KNOWN. Finite partition chains and iterated higher Bell numbers.

The finite result identifies Sudharsan Rajendiran's literal antitone partition chains at
#76084 with the hierarchy sequence defined by the recurrences in @max-otc's #69187.
Alois P. Heinz and Vladimir Kruchinin gave the iterated exponential and Stirling
recurrences for A261280, A139383 and A144150. Geoffrey Critzer recorded the
partition lattice multichain formulation at A144150. Skau and Kristensen,
arXiv:1903.08379, study the iterated partition interpretation.

The higher Bell coefficient and gap-word modules below reproduce the helper
proofs from Mapika's A139383 solution, lefttosolve2/open-math-agents#100390.
The source bridge peels the finest partition. Its coarsenings are partitions
of its quotient. Deleting a point proves the exact second-kind Stirling
multiplicities. The final theorems include the empty chain and the positive-index
gap-word normalization. They are finite identities.

OEIS: https://oeis.org/A144150, https://oeis.org/A261280, https://oeis.org/A139383
-/

namespace HigherBell
open PowerSeries Finset
noncomputable section

def step : PowerSeries ℚ := exp ℚ-1
def tree : ℕ → PowerSeries ℚ
  | 0 => X
  | h+1 => step.subst (tree h)

theorem step_zero : constantCoeff step=0 := by simp [step]

theorem tree_zero (h:ℕ) : constantCoeff (tree h)=0 := by
  induction h with
  | zero => simp [tree]
  | succ h ih => exact constantCoeff_subst_eq_zero ih step step_zero

theorem tree_has (h:ℕ) : HasSubst (tree h) := .of_constantCoeff_zero' (tree_zero h)
theorem step_has : HasSubst step := .of_constantCoeff_zero' step_zero

theorem tree_right (h:ℕ) : tree (h+1)=(tree h).subst step := by
  induction h with
  | zero => simp [tree,subst_X step_has]
  | succ h ih =>
    calc
      tree ((h+1)+1) = step.subst (tree (h+1)) := rfl
      _ = step.subst ((tree h).subst step : PowerSeries ℚ) := by rw [ih]
      _ = (tree (h+1)).subst step := (subst_comp_subst_apply (R:=ℚ) (S:=ℚ) (T:=ℚ) (tree_has h) step_has step).symm

def jet (f:PowerSeries ℚ) (n:ℕ) : ℚ := n.factorial * coeff n f

theorem jet_deriv (f:PowerSeries ℚ) (n:ℕ) : jet (derivative ℚ f) n = jet f (n+1) := by
  rw [jet,jet,coeff_derivative,Nat.factorial_succ];push_cast;ring

theorem jet_mul (f g:PowerSeries ℚ) (n:ℕ) :
    jet (f*g) n = ∑ i ∈ range (n+1), (n.choose i:ℚ)*jet f i*jet g (n-i) := by
  rw [jet,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (n.choose i : ℚ)*(i.factorial:ℚ)*(n-i).factorial=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hi)
  unfold jet
  linear_combination (coeff i f * coeff (n-i) g) * -h

def seeded (h:ℕ) : PowerSeries ℚ := tree (h+1)+1

theorem seeded_zero (h:ℕ) : jet (seeded h) 0=1 := by simp [jet,seeded,coeff_zero_eq_constantCoeff_apply,tree_zero]
theorem jet_seeded (h n:ℕ) (hn:0<n) : jet (seeded h) n = jet (tree (h+1)) n := by
  simp [jet,seeded,coeff_one,hn.ne']
theorem seeded_exp (h:ℕ) : seeded h = (exp ℚ).subst (tree h) := by
  rw [seeded,tree,step,subst_sub (tree_has h)]
  have e : (1:PowerSeries ℚ).subst (tree h) = 1 := by
    rw [←coe_substAlgHom (tree_has h),map_one]
  rw [e];simp

theorem derivative_seeded (h:ℕ) : derivative ℚ (seeded (h+1)) =
    derivative ℚ (seeded h)*seeded (h+1) := by
  rw [seeded_exp,derivative_subst (tree_has _),derivative_exp,←seeded_exp]
  have E : derivative ℚ (seeded h)=derivative ℚ (tree (h+1)) := by simp [seeded]
  rw [E,mul_comm]
end
end HigherBell

namespace HigherBell
open OMA.S_oeis_a139383 Finset PowerSeries
noncomputable section

theorem F_seeded (h n : ℕ) : (F h n : ℚ) = jet (seeded h) n := by
  induction h generalizing n with
  | zero =>
    rw [seeded_exp,tree,X_subst,jet,coeff_exp]
    simp [F, Nat.factorial_ne_zero]
  | succ h ih =>
    have all (m : ℕ) : ∀ f, m≤f → (PF (F h) f m : ℚ) = jet (seeded (h+1)) m := by
      induction m using Nat.strong_induction_on with
      | h m rec =>
        intro f hmf
        cases m with
        | zero => cases f <;> simp [PF,seeded_zero]
        | succ m =>
          obtain ⟨f,rfl⟩ : ∃g,f=g+1 := ⟨f-1,by omega⟩
          rw [PF, Nat.cast_sum,←jet_deriv,derivative_seeded,jet_mul]
          apply Finset.sum_congr rfl
          intro j hj
          have L := mem_range_succ_iff.mp hj
          rw [Nat.cast_mul,Nat.cast_mul,ih,rec (m-j) (by omega) f (by omega),jet_deriv]
    exact all n n (le_refl n)

theorem F_coeff (h n : ℕ) (hn:0<n) :
    (F h n : ℚ) = (n.factorial:ℚ)*coeff n (tree (h+1)) :=
  (F_seeded h n).trans (jet_seeded h n hn)

end
end HigherBell

namespace HigherBell
open OMA.S_oeis_a139383 Finset PowerSeries
noncomputable section

private theorem step_deriv : derivative ℚ step = step+1 := by simp [step,derivative_exp]

theorem stirling_jet (n i : ℕ) :
    jet (step^i) n = (i.factorial:ℚ)*(S2 n i : ℚ) := by
  induction n generalizing i with
  | zero => cases i <;> simp [jet,coeff_zero_eq_constantCoeff_apply,step_zero,S2]
  | succ n ih =>
    cases i with
    | zero => simp [jet,coeff_one,S2]
    | succ i =>
      have D : derivative ℚ (step^(i+1)) =
          (i+1) • (step^(i+1)+step^i) := by
        rw [PowerSeries.derivative_pow,step_deriv]
        simp [nsmul_eq_mul,pow_succ];ring
      rw [←jet_deriv,D]
      have A : jet ((i+1) • (step^(i+1)+step^i)) n =
        ((i:ℚ)+1)*(jet (step^(i+1)) n+jet (step^i) n) := by
        unfold jet
        rw [map_nsmul, map_add]
        simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring
      rw [A,ih,ih,S2,Nat.factorial_succ]
      push_cast
      ring

theorem jet_subst_step (g:PowerSeries ℚ) (n:ℕ) (hn:0<n) :
    jet (g.subst step) n = ∑ i ∈ Icc 1 n, (S2 n i : ℚ)*jet g i := by
  have sf : Function.support (fun i:ℕ=>coeff i g • coeff n (step ^ i)) ⊆ (Icc 1 n : Finset ℕ) := by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.mem_coe, Finset.mem_Icc]
    by_cases i0 : i=0
    · subst i;simp [coeff_one,hn.ne'] at hi
    refine ⟨by omega,?_⟩
    by_contra! h
    have ord := le_order_pow_of_constantCoeff_eq_zero i step_zero
    have nlt : (n:ℕ∞) < (i:ℕ∞) := by exact_mod_cast h
    have e := coeff_of_lt_order (R:=ℚ) n (lt_of_lt_of_le nlt ord)
    simp [e] at hi
  rw [jet,coeff_subst' step_has,finsum_eq_sum_of_support_subset _ sf,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_mul,jet]
  have H:=stirling_jet n i
  unfold jet at H
  linear_combination coeff i g * H

theorem Tl_coeff (h n : ℕ) (hn:0<n) :
    (Tl h n : ℚ) = (n.factorial:ℚ)*coeff n (tree (h+1)) := by
  change _ = jet _ n
  induction h generalizing n with
  | zero =>
    simp only [tree,X_subst,step,jet,map_sub,coeff_one,if_neg hn.ne',sub_zero,coeff_exp,Tl]
    simp [Nat.factorial_ne_zero]
  | succ h ih =>
    rw [tree_right (h+1),jet_subst_step _ n hn,Tl,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_mul,ih _ (mem_Icc.mp hi).1]

end
end HigherBell

namespace HigherBell
open Finset
open scoped BigOperators Classical
noncomputable section
def past {n h : ℕ} (w : Fin n → Fin h) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i => i<j ∧ w i=w j ∧ ∀ l, i<l → l<j → w i≤w l
def gapWeight {n h : ℕ} (w : Fin n → Fin h) : ℝ := ∏ j, 2/((past w j).card+2)
def gapSum (n h : ℕ) : ℝ := ∑ w : Fin n → Fin h, gapWeight w
end
end HigherBell

namespace HigherBell
open Finset
open scoped BigOperators Classical
noncomputable section

-- The word argument here lists the earlier gaps in reverse index order.
def seen (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::v => if b<a then 0 else seen a v + if a=b then 1 else 0

def revPay : List ℕ → ℝ
  | [] => 1
  | a::v => (2/((seen a v : ℝ)+2))*revPay v

def pay (v : List ℕ) : ℝ := revPay v.reverse

theorem seen_zero (u : List ℕ) : seen 0 u = u.count 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => by_cases ha : a=0 <;> simp [seen,ih,ha,Ne.symm]

theorem seen_succ (a : ℕ) (v : List ℕ) : seen (a+1) (v.map Nat.succ) = seen a v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [seen,ih]

theorem seen_cut (a : ℕ) (v u : List ℕ) : seen (a+1) (v.map Nat.succ ++ 0::u) = seen a v := by
  induction v with
  | nil => simp [seen]
  | cons b v ih => simp [seen,ih]

theorem revPay_succ (v : List ℕ) : revPay (v.map Nat.succ)=revPay v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [revPay,seen_succ,ih]

theorem revPay_cut (v u : List ℕ) : revPay (v.map Nat.succ ++ 0::u)=revPay v*(2/((u.count 0:ℝ)+2))*revPay u := by
  induction v with
  | nil => simp [revPay,seen_zero]
  | cons a v ih => simp [revPay,seen_cut,ih]; ring

theorem pay_succ (v : List ℕ) : pay (v.map Nat.succ)=pay v := by
  simp [pay,← List.map_reverse,revPay_succ]

theorem pay_cut (u v : List ℕ) : pay (u++[0]++v.map Nat.succ) = pay u*(2/((u.count 0:ℝ)+2))*pay v := by
  simp [pay,← List.map_reverse,revPay_cut,List.append_assoc];ring

theorem seen_ofFn {h n : ℕ} (w : Fin n → Fin h) (a : ℕ) :
    seen a (List.ofFn (fun j=>(w j).val)).reverse =
    (univ.filter fun i => (w i).val=a ∧ ∀ l, i<l → a≤(w l).val).card := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,seen]
    rw [ih (fun i=>w i.castSucc),Finset.card_filter,Finset.card_filter,Fin.sum_univ_castSucc]
    have H (i:Fin n) : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
    simp [Fin.forall_fin_succ',H]
    by_cases ha : (w (Fin.last n)).val<a
    · simp [ha,not_le.mpr ha,Nat.ne_of_lt ha]
    · simp [ha,le_of_not_gt ha,eq_comm]

theorem past_last {h n : ℕ} (w : Fin (n+1) → Fin h) :
    (past w (Fin.last n)).card = seen (w (Fin.last n)).val
      (List.ofFn (fun i : Fin n => (w i.castSucc).val)).reverse := by
  rw [show (List.ofFn (fun i : Fin n => (w i.castSucc).val)) = List.ofFn (fun i=>( (fun x : Fin n => w x.castSucc) i).val) by rfl,
    seen_ofFn (fun i : Fin n => w i.castSucc)]
  simp only [past,Finset.card_filter,Fin.sum_univ_castSucc,Fin.castSucc_lt_last,Fin.forall_fin_succ',
    Fin.castSucc_lt_castSucc_iff,lt_self_iff_false,forall_const,false_implies,implies_true,and_true,
    true_and,false_and,ite_false,add_zero,Fin.val_inj,Fin.le_def]
  apply sum_congr rfl
  intro i _
  by_cases he : w i.castSucc=w (Fin.last n) <;> simp [he]

theorem past_cast {h n : ℕ} (w : Fin (n+1) → Fin h) (j:Fin n) :
    (past w j.castSucc).card=(past (fun i : Fin n=>w i.castSucc) j).card := by
  have H (i:Fin n) : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
  simp [past,Finset.card_filter, -Finset.sum_boole, Fin.sum_univ_castSucc,Fin.forall_fin_succ',H]

theorem pay_ofFn {h n : ℕ} (w:Fin n→Fin h) :
    pay (List.ofFn fun i => (w i).val)=gapWeight w := by
  induction n with
  | zero => simp [pay,revPay,gapWeight]
  | succ n ih =>
    rw [pay,List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,revPay]
    rw [←past_last,gapWeight,Fin.prod_univ_castSucc]
    have E := ih (fun i:Fin n=>w i.castSucc)
    unfold pay gapWeight at E
    rw [E]
    simp_rw [past_cast]
    ring
end
end HigherBell

namespace HigherBell
open Finset
noncomputable def sc (h n : ℕ) (f : List ℕ → ℝ) : ℝ :=
  ∑ w : Fin n → Fin h, f (List.ofFn fun j => (w j).val)

@[simp] theorem sc_empty (h : ℕ) (f : List ℕ → ℝ) : sc h 0 f = f [] := by simp [sc]

theorem sc_add (h n : ℕ) (f g : List ℕ → ℝ) :
    sc h n (fun u => f u + g u) = sc h n f + sc h n g := by simp [sc, sum_add_distrib]

theorem sc_snoc (h n : ℕ) (f : List ℕ → ℝ) :
    sc h (n+1) f = sc h n (fun u => ∑ j : Fin h, f (u++[j.val])) := by
  unfold sc
  rw [←(Fin.snocEquiv (fun _ : Fin (n+1) => Fin h)).sum_comp
    (fun w => f (List.ofFn fun j => (w j).val)), Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro j _
  change f (List.ofFn fun i => (Fin.snoc (α:=fun _ : Fin (n+1) => Fin h) w j i).val) = _
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

/-- Classify a word by the position of its last zero; its suffix uses only positive letters. -/
theorem sc_last_zero (h n : ℕ) (f : List ℕ → ℝ) :
    sc (h+1) n f = sc h n (fun v => f (v.map Nat.succ)) +
      ∑ i ∈ range n, sc (h+1) i (fun u => sc h (n-1-i) (fun v => f (u++[0]++v.map Nat.succ))) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let J (u : List ℕ) := ∑ j : Fin h, f (u++[j.val+1])
    have last : sc (h+1) (n+1) f = sc (h+1) n (fun u => f (u++[0])) + sc (h+1) n J := by
      rw [sc_snoc,←sc_add]
      congr 1; funext u
      rw [Fin.sum_univ_succ]; rfl
    rw [last, ih J, sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self,sc_empty,List.map_nil,List.append_nil]
    have first : sc h n (fun v => J (v.map Nat.succ)) = sc h (n+1) (fun v => f (v.map Nat.succ)) := by
      rw [sc_snoc]
      congr 1
      funext v
      simp [J]
    rw [first]
    have body (i : ℕ) (hi : i ∈ range n) :
        sc (h+1) i (fun u => sc h (n-1-i) (fun v => J (u++[0]++v.map Nat.succ))) =
        sc (h+1) i (fun u => sc h (n-i) (fun v => f (u++[0]++v.map Nat.succ))) := by
      have hin := mem_range.mp hi
      have hi' : n-i=(n-1-i)+1 := by omega
      rw [hi']
      congr 1
      funext u
      rw [sc_snoc]
      congr 1
      funext v
      simp [J,List.append_assoc]
    rw [sum_congr rfl body]
    ring
end HigherBell

namespace HigherBell
open PowerSeries Finset
open scoped BigOperators Classical
noncomputable section

def tier (h k n : ℕ) : ℝ := (coeff (n+1) (tree h ^ (k+1)):ℚ) / ((k+1).factorial:ℝ)

theorem ordered (h n : ℕ) : (coeff (n+1) (tree (h+1)):ℚ) = ∑ k ∈ range (n+1), tier h k n := by
  have sf : Function.support (fun i:ℕ => coeff i step • coeff (n+1) (tree h ^i)) ⊆ (range (n+2) : Finset ℕ) := by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [mem_range,mem_coe]
    by_contra! hi'
    have hi'' : ((n+1:ℕ):ℕ∞)<(i:ℕ∞) := by exact_mod_cast (show n+1 < i from by omega)
    have hh:=coeff_of_lt_order (R:=ℚ) (n+1) (lt_of_lt_of_le hi'' (le_order_pow_of_constantCoeff_eq_zero i (tree_zero h)))
    simp [hh] at hi
  rw [tree,coeff_subst' (tree_has h),finsum_eq_sum_of_support_subset _ sf,sum_range_succ']
  simp [step,coeff_one,coeff_exp,smul_eq_mul,tier,div_eq_inv_mul]

theorem tier_zero (h n : ℕ) : tier h 0 n = (coeff (n+1) (tree h) : ℚ) := by simp [tier]

theorem coeff_step_product (f g : PowerSeries ℚ) (hf : constantCoeff f=0) (hg : constantCoeff g=0) (n:ℕ) :
    coeff (n+1) (f*g) = ∑ i ∈ range n, coeff (i+1) f * coeff ((n-1-i)+1) g := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
  simp only [coeff_zero_eq_constantCoeff_apply,hf,zero_mul,add_zero]
  rw [sum_range_succ]
  simp only [Nat.sub_self,coeff_zero_eq_constantCoeff_apply,hg,mul_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  have : n+1-(i+1)=(n-1-i)+1 := by have := mem_range.mp hi;omega
  rw [this]

theorem tier_succ (h k n:ℕ) :
    tier h (k+1) n = ∑ i ∈ range n, tier h k i / ((k:ℝ)+2) * (coeff ((n-1-i)+1) (tree h):ℚ) := by
  have hc : constantCoeff (tree h^(k+1))=0 := by simp [tree_zero]
  rw [tier,pow_succ,coeff_step_product _ _ hc (tree_zero h),Rat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [tier,Nat.factorial_succ (k+1),Rat.cast_mul]
  push_cast
  field_simp
  ring
end
end HigherBell

namespace HigherBell
open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section

def fee (u:List ℕ) : ℝ := pay u / 2^u.length
theorem fee_succ (v:List ℕ) : fee (v.map Nat.succ)=fee v := by simp [fee,pay_succ]
theorem fee_cut (u v:List ℕ) : fee (u++[0]++v.map Nat.succ)=fee u / ((u.count 0:ℝ)+2) * fee v := by
  unfold fee
  rw [pay_cut]
  simp [pow_add,pow_succ]
  ring

theorem zeros_succ (v : List ℕ) : (v.map Nat.succ).count 0=0 := by
  induction v with | nil => rfl | cons a v ih => simp [ih]

def part (h k n:ℕ) := sc (h+1) n (fun u=>if u.count 0=k then fee u else 0)

theorem part_zero (h n:ℕ) : part h 0 n=sc h n fee := by
  rw [part,sc_last_zero]
  simp only [zeros_succ,fee_succ,if_true,List.count_append,List.count_singleton_self,add_zero,Nat.add_one_ne_zero,if_false]
  simp [sc]

theorem part_succ (h k n:ℕ) : part h (k+1) n =
    ∑ i ∈ range n, part h k i / ((k:ℝ)+2) * sc h (n-1-i) fee := by
  rw [part,sc_last_zero]
  simp only [zeros_succ,Nat.zero_ne_add_one,ite_false,sc,Finset.sum_const_zero,zero_add,List.count_append,
    List.count_singleton_self,add_zero,Nat.add_right_cancel_iff,fee_cut]
  apply sum_congr rfl
  intro i _
  simp only [part,sc,Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases he : (List.ofFn fun j => ((w j):ℕ)).count 0=k
  · simp [he,Finset.mul_sum]
  · simp [he]

theorem sum_part (h n:ℕ) : sc (h+1) n fee = ∑ k ∈ range (n+1), part h k n := by
  simp only [part,sc]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hc : (List.ofFn fun i => ((w i):ℕ)).count 0 ≤ n := by simpa using List.count_le_length (a:=0) (l:=List.ofFn fun i => ((w i):ℕ))
  simp [Finset.sum_ite_eq,hc]

theorem mass_tree (h n:ℕ) : sc h n fee = (coeff (n+1) (tree h):ℚ) := by
  induction h generalizing n with
  | zero =>
    cases n with
    | zero => simp [fee,pay,revPay,tree]
    | succ n => simp [sc,tree,coeff_X]
  | succ h ih =>
    have byCount (k n : ℕ) : part h k n=tier h k n := by
      induction k generalizing n with
      | zero => rw [part_zero,ih,tier_zero]
      | succ k kh =>
        rw [part_succ,tier_succ]
        apply sum_congr rfl
        intro i _
        rw [kh,ih]
    rw [sum_part,ordered]
    exact sum_congr rfl (fun k _ => byCount k n)

theorem gap_tree (n h : ℕ) : (coeff (n+1) (tree h) : ℚ) = gapSum n h / 2^n := by
  rw [←mass_tree]
  simp [sc,fee,pay_ofFn,gapSum,Finset.sum_div]
end
end HigherBell

namespace BellChains
noncomputable section
open Finset
abbrev Parts (α : Type) [Fintype α] [DecidableEq α] := Finpartition (Finset.univ : Finset α)
abbrev Chain (h : ℕ) (α : Type) [Preorder α] := {f : Fin h → α // Antitone f}

section Parts
variable {α : Type} [Fintype α] [DecidableEq α]

private abbrev rel (P : Parts α) := Setoid.ker P.part

private theorem rel_iff (P : Parts α) (a b : α) : rel P a b ↔ b ∈ P.part a := by
  rw [P.mem_part_iff_part_eq_part (by simp) (by simp)]
  exact eq_comm

private theorem refine_iff (P Q : Parts α) : P ≤ Q ↔ rel P ≤ rel Q := by
  constructor
  · intro h a b hab
    obtain ⟨c,hc,hc'⟩ := h (P.part_mem.2 (Finset.mem_univ a))
    apply (rel_iff Q a b).2
    rw [Q.part_eq_of_mem hc (hc' (P.mem_part (by simp)))]
    exact hc' ((rel_iff P a b).1 hab)
  · intro h b hb
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hb
    refine ⟨Q.part a, by simp, fun x hx => (rel_iff Q a x).1 (h ((rel_iff P a x).2 ?_))⟩
    rwa [P.part_eq_of_mem hb ha]

def partsSetoid : Parts α ≃o Setoid α := by
  classical
  have inv (r : Setoid α) : rel (Finpartition.ofSetoid r) = r := by
    apply Setoid.ext
    intro a b
    rw [rel_iff, Finpartition.mem_part_ofSetoid_iff_rel]
  exact
    { toFun := rel
      invFun := fun r => Finpartition.ofSetoid r
      left_inv := fun p => le_antisymm
        ((refine_iff _ _).2 (inv (rel p)).le) ((refine_iff _ _).2 (inv (rel p)).ge)
      right_inv := inv
      map_rel_iff' := (refine_iff _ _).symm }

def partsQuotient (P : Parts α) : Quotient (partsSetoid P) ≃ P.parts := by
  let f (a : α) : P.parts := ⟨P.part a, by simp⟩
  have surj : Function.Surjective f := by
    rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hb
    exact ⟨a, Subtype.ext (P.part_eq_of_mem hb ha)⟩
  have e : partsSetoid P = Setoid.ker f := by
    apply Setoid.ext
    intro a b
    change P.part a = P.part b ↔ f a = f b
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact (Quotient.congrRight (Setoid.ext_iff.mp e)).trans (Setoid.quotientKerEquivOfSurjective f surj)
end Parts

def relabel {α β : Type} (e : α ≃ β) : Setoid α ≃o Setoid β where
  toFun r := r.comap e.symm
  invFun r := r.comap e
  left_inv r := by ext a b; simp [Setoid.comap_rel]
  right_inv r := by ext a b; simp [Setoid.comap_rel]
  map_rel_iff' := by
    intro r s
    change (r.comap e.symm ≤ s.comap e.symm) ↔ r ≤ s
    constructor
    · intro h a b hab
      simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using
        @h (e a) (e b) (by simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using hab)
    · exact fun h a b hab => h hab

def chainCongr {α β : Type} [Preorder α] [Preorder β] (h : ℕ) (e : α ≃o β) :
    Chain h α ≃ Chain h β where
  toFun f := ⟨fun i => e (f.val i), e.monotone.comp_antitone f.property⟩
  invFun f := ⟨fun i => e.symm (f.val i), e.symm.monotone.comp_antitone f.property⟩
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp

private theorem anti_congr {α : Type} [Preorder α] {a b : α} (h : ℕ) (e : a = b) :
    HEq (@Antitone (Fin h) {x : α // a ≤ x} _ _) (@Antitone (Fin h) {x : α // b ≤ x} _ _) := by
  subst b; rfl

def chainSnoc {α : Type} [Preorder α] (h : ℕ) :
    Chain (h+1) α ≃ Σ p : α, Chain h {q : α // p ≤ q} where
  toFun f := ⟨f.val (Fin.last h), ⟨fun i => ⟨f.val i.castSucc, f.property (Fin.le_last _)⟩,
    fun i j hij => f.property (Fin.castSucc_le_castSucc_iff.mpr hij)⟩⟩
  invFun u := ⟨Fin.snoc (fun i => (u.2.val i).val) u.1, by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_refl _
      | cast i => simpa using (u.2.val i).property
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (Fin.not_le.mpr (Fin.castSucc_lt_last j) hij)
      | cast i => simpa using u.2.property (show i ≤ j by simpa using hij)⟩
  left_inv f := by
    apply Subtype.ext; funext i; induction i using Fin.lastCases <;> simp
  right_inv u := by
    rcases u with ⟨p,f⟩
    apply Sigma.ext (by simp)
    apply (Subtype.heq_iff_coe_heq (by simp) (anti_congr h (by simp))).mpr
    apply Function.hfunext (by rfl)
    intro i j hij
    have := eq_of_heq hij
    subst j
    apply (Subtype.heq_iff_coe_heq (by simp) (by simp)).mpr
    simp

def peel (h : ℕ) (α : Type) :
    Chain (h+1) (Setoid α) ≃ Σ r : Setoid α, Chain h (Setoid (Quotient r)) :=
  (chainSnoc h).trans (Equiv.sigmaCongrRight fun r => chainCongr h (Setoid.correspondence r))

end
end BellChains

namespace BellChains
noncomputable section
variable {α : Type}

def classLabel (r : Setoid α) (q : Option (Quotient r)) : Option α → Option (Quotient r)
  | none => q
  | some x => some (Quotient.mk r x)

abbrev extend (r : Setoid α) (q : Option (Quotient r)) := Setoid.ker (classLabel r q)

theorem restrict_extend (r : Setoid α) (q : Option (Quotient r)) :
    (extend r q).comap some = r := by
  apply Setoid.ext
  intro x y
  change some (Quotient.mk r x) = some (Quotient.mk r y) ↔ r x y
  rw [Option.some.injEq, Quotient.eq]

theorem extend_inj (r : Setoid α) (p q : Option (Quotient r)) (h : extend r p = extend r q) :
    p = q := by
  have eqs (x : α) : p = some (Quotient.mk r x) ↔ q = some (Quotient.mk r x) :=
    Setoid.ext_iff.mp h none (some x)
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some b =>
      induction b using Quotient.inductionOn with | _ x =>
        exact (eqs x).2 rfl
  | some a =>
    induction a using Quotient.inductionOn with | _ x =>
      exact ((eqs x).1 rfl).symm

def extendEquiv : (Σ r : Setoid α, Option (Quotient r)) ≃ Setoid (Option α) :=
  Equiv.ofBijective (fun p => extend p.1 p.2) (by
    constructor
    · rintro ⟨r,p⟩ ⟨s,q⟩ h
      have h' := congrArg (fun z : Setoid (Option α) => z.comap some) h
      change (extend r p).comap some = (extend s q).comap some at h'
      rw [restrict_extend, restrict_extend] at h'
      subst s
      exact congrArg (Sigma.mk r) (extend_inj r p q h)
    · intro s
      let r := s.comap some
      by_cases h : ∃ x, s none (some x)
      · obtain ⟨x,hx⟩ := h
        refine ⟨⟨r,some (Quotient.mk r x)⟩, Setoid.ext fun a b => ?_⟩
        cases a <;> cases b
        · exact ⟨fun _ => s.refl _, fun _ => rfl⟩
        · change some (Quotient.mk r x) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]
          exact ⟨fun h => s.trans hx h, fun h => s.trans (s.symm hx) h⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r x) ↔ _
          rw [Option.some.injEq, Quotient.eq]
          exact ⟨fun h => s.trans h (s.symm hx), fun h => s.trans h hx⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]; rfl
      · refine ⟨⟨r,none⟩, Setoid.ext fun a b => ?_⟩
        cases a <;> cases b
        · exact ⟨fun _ => s.refl _, fun _ => rfl⟩
        · exact ⟨(fun he => by cases he), fun h' => (h ⟨_,h'⟩).elim⟩
        · exact ⟨(fun he => by cases he), fun h' => (h ⟨_,s.symm h'⟩).elim⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]; rfl)

theorem count_none (r : Setoid α) [Finite α] :
    Nat.card (Quotient (extend r none)) = Nat.card (Quotient r) + 1 := by
  classical
  have surj : Function.Surjective (classLabel r none) := by
    intro q; cases q with
    | none => exact ⟨none,rfl⟩
    | some q => induction q using Quotient.inductionOn with | _ a => exact ⟨some a,rfl⟩
  let := Fintype.ofFinite (Quotient r)
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ surj)]
  simp [Nat.card_eq_fintype_card]

theorem count_some (r : Setoid α) (c : Quotient r) :
    Nat.card (Quotient (extend r (some c))) = Nat.card (Quotient r) := by
  let f : Option α → Quotient r := Option.elim' c (Quotient.mk r)
  have eqrel : extend r (some c) = Setoid.ker f := by
    apply Setoid.ext
    intro a b
    cases a <;> cases b <;> exact Option.some_inj
  have surj : Function.Surjective f := by
    intro q; induction q using Quotient.inductionOn with | _ a => exact ⟨some a,rfl⟩
  rw [eqrel]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ surj)
end
end BellChains

namespace BellChains
noncomputable section
open Finset OMA.S_oeis_a139383
local instance finiteSetoid {α : Type} [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => r.r) (fun _ _ h => Setoid.ext fun a b =>
    Iff.of_eq (congrFun (congrFun h a) b))
local instance setoidFintype {α : Type} [Finite α] : Fintype (Setoid α) := Fintype.ofFinite _

def weights (α : Type) [Finite α] (f : ℕ → ℕ) : ℕ :=
  ∑ r : Setoid α, f (Nat.card (Quotient r))

theorem weights_congr {α β : Type} [Finite α] [Finite β] (e : α ≃ β) (f : ℕ → ℕ) :
    weights α f = weights β f := by
  apply Fintype.sum_equiv (relabel e).toEquiv
  intro r
  apply congrArg f
  apply Nat.card_congr
  apply Quotient.congr e
  intro x y
  change r x y ↔ r (e.symm (e x)) (e.symm (e y)); simp

theorem weights_option (α : Type) [Finite α] (f : ℕ → ℕ) :
    weights (Option α) f = weights α (fun k => k*f k+f (k+1)) := by
  classical
  let (r : Setoid α) := Fintype.ofFinite (Quotient r)
  unfold weights
  rw [← extendEquiv.sum_comp (fun r : Setoid (Option α) => f (Nat.card (Quotient r))), Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_option]
  change f (Nat.card (Quotient (extend r none))) +
    (∑ x : Quotient r, f (Nat.card (Quotient (extend r (some x))))) = _
  simp [count_none,count_some,Nat.card_eq_fintype_card,add_comm]

theorem s2_high (n k : ℕ) (h : n < k) : S2 n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [S2]
  | succ n ih => cases k with
    | zero => omega
    | succ k => rw [S2,ih _ (by omega),ih _ (by omega)]; simp

theorem s2_shift (n : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range (n+2), S2 (n+1) k * f k) =
      ∑ k ∈ range (n+1), S2 n k * (k*f k+f (k+1)) := by
  let g (k : ℕ) := S2 n k * (k*f k)
  have shift : (∑ k ∈ range (n+1), g (k+1)) = ∑ k ∈ range (n+1), g k := by
    have e := sum_range_succ' g (n+1)
    rw [sum_range_succ] at e
    simpa [g,s2_high n (n+1) (by omega)] using e.symm
  rw [sum_range_succ' _ (n+1)]
  simp only [S2,zero_mul,add_zero,add_mul,mul_add,sum_add_distrib]
  congr 1
  rw [← sum_add_distrib]
  convert shift using 1
  apply sum_congr rfl
  intro k _
  dsimp [g]
  ring

theorem weights_stirling (n : ℕ) (f : ℕ → ℕ) :
    weights (Fin n) f = ∑ k ∈ range (n+1), S2 n k * f k := by
  induction n generalizing f with
  | zero =>
    have : Subsingleton (Setoid (Fin 0)) := ⟨fun p q => Setoid.ext fun a _ => a.elim0⟩
    let : Unique (Setoid (Fin 0)) := uniqueOfSubsingleton ⊥
    simp [weights,S2]
  | succ n ih =>
    rw [weights_congr (finSuccEquiv n) f,weights_option,ih,s2_shift]

end
end BellChains

namespace BellChains
noncomputable section
open Finset OMA.S_oeis_a139383
attribute [local instance] finiteSetoid setoidFintype

private theorem zero_chains (α : Type) [Preorder α] : Nat.card (Chain 0 α) = 1 := by
  have : Subsingleton (Chain 0 α) := ⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩
  apply Nat.card_of_subsingleton ⟨Fin.elim0, fun {i} => i.elim0⟩

theorem chain_stirling (h : ℕ) (α : Type) [Finite α] [Nonempty α] :
    Nat.card (Chain h (Setoid α)) = Tl h (Nat.card α) := by
  induction h generalizing α with
  | zero => rw [zero_chains,Tl]
  | succ h ih =>
    rw [Nat.card_congr (peel h α),Nat.card_sigma]
    change (∑ r : Setoid α, Nat.card (Chain h (Setoid (Quotient r)))) = _
    calc
      _ = weights α (Tl h) := by
        apply sum_congr rfl
        intro r _
        have : Nonempty (Quotient r) := ‹Nonempty α›.map (Quotient.mk r)
        exact ih (Quotient r)
      _ = _ := ?_ 
    rw [weights_congr (Finite.equivFin α) (Tl h),weights_stirling,Tl]
    have npos : 0 < Nat.card α := Nat.card_pos
    have r : range (Nat.card α + 1) = insert 0 (Icc 1 (Nat.card α)) := by
      ext j
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    rw [r,sum_insert (by simp)]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
    simp [hk,S2]

/-- Literal antitone partition chains agree at every height with the hierarchy coefficient. -/
theorem finpartition_jet (h n : ℕ) (hn : 0 < n) :
    (Nat.card (Chain h (Finpartition (Finset.univ : Finset (Fin n)))) : ℚ) =
    (n.factorial : ℚ) * PowerSeries.coeff n (HigherBell.tree (h+1)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [Nat.card_congr (chainCongr h (partsSetoid (α := Fin n))),chain_stirling]
  simpa using HigherBell.Tl_coeff h n hn

/-- Equality of the literal sequence registrations at all indices, including zero. -/
theorem registered_eq (n : ℕ) : OMA.S_oeis_a261280.a n = OMA.S_oeis_a139383.b n := by
  cases n with
  | zero => exact zero_chains _
  | succ n =>
    apply Nat.cast_injective (R := ℚ)
    exact (finpartition_jet (n+1) (n+1) (by omega)).trans
      (HigherBell.F_coeff (n+1) (n+1) (by omega)).symm

#print axioms finpartition_jet
#print axioms registered_eq
end
end BellChains

namespace BellChains
open HigherBell
/-- Exact finite normalization of the literal canonical sequence on the positive indices. -/
theorem registered_gap (n : ℕ) :
    (OMA.S_oeis_a261280.a (n+1) : ℝ) =
      (n+1).factorial * gapSum n (n+2) / (2:ℝ)^n := by
  have c := finpartition_jet (n+1) (n+1) (by omega)
  change (OMA.S_oeis_a261280.a (n+1) : ℚ) = _ at c
  have d := congrArg (fun q : ℚ => (q : ℝ)) c
  push_cast at d
  rw [d, gap_tree]
  ring
#print axioms registered_gap
end BellChains

