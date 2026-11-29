import OMAStatements.S_oeis_a316918

/-!
# The least start for decimal-prefix partial sums is 60

A 26-term branch from 60 reaches sum 595. Appending the integer part of the
current sum divided by nine gives distinct increasing terms forever and
preserves the prefix condition. An exhaustive search for the first six terms
proves that every infinite continuation has starting value at least 60.
-/

namespace DecimalStart
open OMA.S_oeis_a316918

private theorem dec_drop (k y : ℕ) : Nat.digits 10 (y/10^k) = (Nat.digits 10 y).drop k := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    by_cases hy : y=0
    · subst y; simp
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, ih, Nat.digits_eq_cons_digits_div (by decide) hy]
      rfl

private theorem small_step {s x : ℕ} (hs : 0 < s) (h : s < 99) (hx : 0 < x)
    (pref : dec x <+: dec (s+x)) : x ≤ s/9 ∧ s ≤ 9*x+9 := by
  rw [dec,dec,List.reverse_prefix] at pref
  obtain ⟨l,he⟩ := pref
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (s+x)/10^k=x := by
    refine ⟨l.length,(Nat.digits_inj_iff (b:=10)).mp ?_⟩
    rw [dec_drop,←he,List.drop_left]
  have ht : 0<10^k := by positivity
  have low := Nat.div_mul_le_self (s+x) (10^k)
  rw [hk] at low
  have k1 : k=1 := by
    have h0 : k≠0 := by rintro rfl; simp at hk;omega
    by_contra hn
    have h2 : 2≤k := by omega
    have hb : 100 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0<10) h2
    have mul := Nat.mul_le_mul_left x hb
    omega
  subst k
  norm_num at hk
  omega

private def dead : ℕ → ℕ → List ℕ → Bool
  | 0,_,_ => false
  | f+1,s,u => decide (s<99) && (List.range (s/9+1)).all (fun x =>
      if x=0 ∨ x∈u ∨ 9*x+9<s then true else dead f (s+x) (x::u))

private def partialSum (f : ℕ → ℕ) (i : ℕ) := ∑ j ∈ Finset.range i, f j

private theorem dead_excludes {f : ℕ → ℕ} (hf : admissible f) (fuel : ℕ)
    {i : ℕ} {u : List ℕ} (hs : 0 < partialSum f i)
    (old : ∀ x∈u, ∃ j < i, f j=x) (hd : dead fuel (partialSum f i) u=true) : False := by
  induction fuel generalizing i u with
  | zero => simp [dead] at hd
  | succ fuel ih =>
    simp only [dead,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hd
    have step : partialSum f (i+1)=partialSum f i+f i := Finset.sum_range_succ _ _
    have pref := hf.2.2 i
    change dec (f i) <+: dec (partialSum f (i+1)) at pref
    rw [step] at pref
    have cand := small_step hs hd.1 (hf.1 _) pref
    have unused : f i ∉u := by
      intro mem
      obtain ⟨j,hj,eq⟩ := old _ mem
      exact (Nat.ne_of_lt hj) (hf.2.1 eq)
    have next := hd.2 (f i) (List.mem_range.mpr (by omega))
    have cond : ¬(f i=0 ∨ f i∈u ∨ 9*f i+9<partialSum f i) := by
      rintro (hzero|hmem|hlarge)
      · exact Nat.ne_of_gt (hf.1 i) hzero
      · exact unused hmem
      · exact (not_lt_of_ge cand.2) hlarge
    rw [if_neg cond,←step] at next
    apply ih (i:=i+1) (u:=f i::u) (by rw [step];omega) _ next
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨i,by omega,rfl⟩
    · obtain ⟨j,hj,eq⟩ := old z hz
      exact ⟨j,by omega,eq⟩

theorem start_at_least_sixty {f : ℕ → ℕ} (hf : admissible f) : 60 ≤ f 0 := by
  by_contra! low
  have check : ∀ i : Fin 60, 0 < i.val → dead 5 i.val [i.val]=true := by decide
  have hd := check ⟨f 0,low⟩ (hf.1 0)
  have h : partialSum f 1 = f 0 := by simp [partialSum]
  apply dead_excludes hf 5 (i:=1) (u:=[f 0]) (by rw[h];exact hf.1 0) _ (by simpa only [h] using hd)
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨0,by decide,rfl⟩

end DecimalStart

namespace DecimalStart
open OMA.S_oeis_a316918

def initial : List ℕ := [60,6,7,8,9,10,1,11,12,13,15,16,18,20,2,23,25,28,31,3,35,39,43,48,53,59]
def tailSum : ℕ → ℕ
  | 0 => 595
  | n+1 => tailSum n + tailSum n/9

def term (n : ℕ) : ℕ := if n<26 then initial[n]! else tailSum (n-26)/9
def total (n : ℕ) : ℕ := if n<26 then (initial.take n).sum else tailSum (n-26)

private theorem tail_ge (n : ℕ) : 595 ≤ tailSum n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tailSum]; omega

private theorem tail_strict : StrictMono (fun n => tailSum n/9) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := tail_ge n
  simp only [tailSum]
  omega

private theorem init_bounds : ∀ i : Fin 26, 0 < initial[i.val]! ∧ initial[i.val]!≤60 := by decide
private theorem init_inj : ∀ i j : Fin 26, initial[i.val]! = initial[j.val]! → i = j := by decide
private theorem init_decimal : ∀ i : Fin 26, dec (initial[i.val]!) <+: dec ((initial.take (i.val+1)).sum) := by decide

private theorem total_eq (n : ℕ) : total n = ∑ i ∈ Finset.range n, term i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,←ih]
    by_cases h : n<26
    · have f : ∀ i : Fin 26, total (i.val+1)=total i.val + term i.val := by decide
      exact f ⟨n,h⟩
    · have hn : ¬n+1<26 := by omega
      have he : n+1-26=(n-26)+1 := by omega
      simp [total,term,h,hn,he,tailSum]

theorem valid : admissible term := by
  refine ⟨?_,?_,?_⟩
  · intro n
    unfold term
    split_ifs with h
    · exact (init_bounds ⟨n,h⟩).1
    · have := tail_ge (n-26);omega
  · intro i j he
    by_cases hi:i<26 <;> by_cases hj:j<26
    · exact congrArg Fin.val (init_inj ⟨i,hi⟩ ⟨j,hj⟩ (by simpa [term,hi,hj] using he))
    · have bnd : initial[i]! ≤ 60 := (init_bounds ⟨i,hi⟩).2; have := tail_ge (j-26)
      simp only [term,if_pos hi,if_neg hj] at he;omega
    · have bnd : initial[j]! ≤ 60 := (init_bounds ⟨j,hj⟩).2; have := tail_ge (i-26)
      simp only [term,if_neg hi,if_pos hj] at he;omega
    · simp only [term,if_neg hi,if_neg hj] at he
      have he' := tail_strict.injective he
      omega
  · intro n
    rw [←total_eq]
    by_cases hn:n<26
    · have f : ∀ i : Fin 26, dec (term i.val) <+: dec (total (i.val+1)) := by decide
      exact f ⟨n,hn⟩
    · have hs : ¬n+1<26 := by omega
      have he : n+1-26=(n-26)+1 := by omega
      simp only [term,hn,hs,if_false,total,he,tailSum]
      set s := tailSum (n-26)
      have hmin : 595 ≤ s := tail_ge _
      have hd : (s+s/9)/10=s/9 := by omega
      unfold dec
      rw [List.reverse_prefix,Nat.digits_eq_cons_digits_div (by decide : 1<10) (by omega : s+s/9≠0),hd]
      exact List.suffix_cons _ _

theorem start_sixty : ∃ f : ℕ → ℕ, admissible f ∧ f 0=60 := ⟨term,valid,rfl⟩
end DecimalStart

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316918.main) := by
  intro bound
  obtain ⟨f,h,h0⟩ := DecimalStart.start_sixty
  have := bound f h
  omega
