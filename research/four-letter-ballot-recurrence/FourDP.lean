import OMAStatements.S_oeis_a215561

/-!
# The inventory recurrence for Heinz's equal-content ballot words

Alois P. Heinz gives this dynamic program at OEIS A215561 and A215562.
The input below is the finite word cardinal from Sudharsan Rajendiran's
registered A215561 statement (#75284). The proof removes the last letter
and handles every prefix, including the full word. In the four-coordinate
form the order is +1,+3,−1,−3, corresponding to source letters 2,1,3,4.
-/
namespace FourBallot
open Finset OMA.S_oeis_a215561

def count {m r : ℕ} (w : Fin m → Fin r) (i : Fin r) : ℕ :=
  (univ.filter (fun j => w j=i)).card

def admissible {m r : ℕ} (w : Fin m → Fin r) : Prop :=
  ∀ j ≤ m, 2*prefixSum w j ≤ j*(r+1)

def weight {r : ℕ} (v : Fin r → ℕ) := ∑ j, v j*((j:ℕ)+1)
def previous {r : ℕ} (v : Fin r→ℕ) (i j : Fin r) := v j - if j=i then 1 else 0

/-- Number of admissible words of given length and inventory. -/
def run (r : ℕ) : ℕ → (Fin r → ℕ) → ℕ
  | 0,v => if ∀ j,v j=0 then 1 else 0
  | m+1,v => if 2*weight v ≤ (m+1)*(r+1) then
      ∑ i, if 0<v i then run r m (previous v i) else 0 else 0

open Classical in
noncomputable def words (r m : ℕ) (v : Fin r→ℕ) : ℕ :=
  (univ.filter (fun w : Fin m → Fin r => (∀ i,count w i=v i) ∧ admissible w)).card

private theorem total {m r : ℕ} (w : Fin m → Fin r) : prefixSum w m=weight (count w) := by
  simp only [prefixSum,Fin.is_lt,Finset.filter_true,weight,count,Finset.card_filter,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul]

private theorem initial {m r : ℕ} (w : Fin m → Fin r) (i : Fin r) {j : ℕ} (hj : j ≤ m) :
    prefixSum (Fin.snoc w i) j = prefixSum w j := by
  simp only [prefixSum,sum_filter,Fin.sum_univ_castSucc (n:=m),Fin.snoc_castSucc,
    Fin.snoc_last,Fin.val_last,if_neg (by omega : ¬ m < j),add_zero,Fin.val_castSucc]

private theorem freq {m r : ℕ} (w : Fin m → Fin r) (i j : Fin r) :
    count (Fin.snoc w i) j = count w j + if i=j then 1 else 0 := by
  simp only [count,card_filter,Fin.sum_univ_castSucc (n:=m),Fin.snoc_castSucc,Fin.snoc_last]

private theorem counts_iff {m r : ℕ} (w : Fin m → Fin r) (i : Fin r) (v : Fin r→ℕ) :
    (∀j,count (Fin.snoc w i) j=v j) ↔ 0<v i ∧ ∀j,count w j=previous v i j := by
  simp only [freq]
  constructor
  · intro h
    have t:=h i
    simp only [if_true] at t
    refine ⟨by omega, fun j=>?_⟩
    have z:=h j
    by_cases hj : j=i
    · subst j; simp [previous]; omega
    · simpa [previous,hj,Ne.symm hj] using z
  · rintro ⟨hi,h⟩ j
    rw [h,previous]
    by_cases hj : j=i
    · subst j; simp; omega
    · simp [hj,Ne.symm hj]

private theorem snoc_ok {m r : ℕ} (w : Fin m → Fin r) (i : Fin r) (v : Fin r→ℕ) :
    ((∀j,count (Fin.snoc w i) j=v j) ∧ admissible (Fin.snoc w i)) ↔
    2*weight v≤(m+1)*(r+1) ∧ 0<v i ∧ (∀j,count w j=previous v i j) ∧ admissible w := by
  constructor
  · rintro ⟨cs,ok⟩
    have end_ok := ok (m+1) le_rfl
    rw [total,funext cs] at end_ok
    obtain ⟨hi,prior⟩ := (counts_iff w i v).mp cs
    refine ⟨end_ok,hi,prior,fun j hj=>?_⟩
    have hh:=ok j (by omega)
    rwa [initial w i hj] at hh
  · rintro ⟨end_ok,hi,prior,ok⟩
    have cs := (counts_iff w i v).mpr ⟨hi,prior⟩
    refine ⟨cs,fun j hj=>?_⟩
    by_cases h : j ≤ m
    · rw [initial w i h];exact ok j h
    · have e : j=m+1 := by omega
      rw [e,total,funext cs];exact end_ok

theorem literal (r m : ℕ) (v : Fin r→ℕ) : words r m v=run r m v := by
  classical
  induction m generalizing v with
  | zero =>
    by_cases h : ∀ j,v j=0
    · simp [words,count,admissible,prefixSum,run,h]
    · have hh : ¬∀j,0=v j := by simpa only [eq_comm] using h
      simp [words,count,admissible,prefixSum,run,h,hh]
  | succ m ih =>
    rw [words,card_filter,←(Fin.snocEquiv (fun _ : Fin (m+1)=>Fin r)).sum_comp,Fintype.sum_prod_type]
    change (∑ i : Fin r, ∑ w : Fin m → Fin r,
      if ((∀j,count (Fin.snoc w i) j=v j) ∧ admissible (Fin.snoc w i)) then 1 else 0)=_
    simp only [snoc_ok,run]
    by_cases end_ok : 2*weight v≤(m+1)*(r+1)
    · simp only [end_ok,true_and,if_true]
      apply sum_congr rfl
      intro i _
      by_cases hi : 0<v i
      · simp only [hi,true_and,if_true]
        rw [←ih,words,card_filter]
      · simp [hi]
    · simp [end_ok]

theorem registered (r n : ℕ) : A r n=run r (r*n) (fun _ => n) := by
  classical
  rw [←literal,A,words]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro w _
  rfl

def inventory (a b c d : ℕ) : Fin 4→ℕ := ![b,a,c,d]
def dp (a b c d : ℕ) := run 4 (a+b+c+d) (inventory a b c d)

theorem four (n : ℕ) : A 4 n=dp n n n n := by
  rw [registered,dp,show 4*n=n+n+n+n by omega]
  congr 1
  funext i;fin_cases i <;> rfl

theorem dp_zero : dp 0 0 0 0=1 := by decide

theorem dp_next (a b c d : ℕ) (h : 0<a+b+c+d) :
  dp a b c d = if c+3*d≤a+3*b then
      (if 0<a then dp (a-1) b c d else 0) +
      (if 0<b then dp a (b-1) c d else 0) +
      (if 0<c then dp a b (c-1) d else 0) +
      (if 0<d then dp a b c (d-1) else 0) else 0 := by
  let m:=a+b+c+d-1
  have eq : a+b+c+d=m+1 := by dsimp [m];omega
  have bound : 2*weight (inventory a b c d)≤(m+1)*(4+1) ↔ c+3*d≤a+3*b := by
    simp [weight,inventory,Fin.sum_univ_succ,←eq]
    omega
  conv_lhs => rw [dp,eq,run]
  simp only [bound]
  congr 1
  let v:=inventory a b c d
  have p0 : previous v 0=inventory a (b-1) c d := by funext i;fin_cases i <;> rfl
  have p1 : previous v 1=inventory (a-1) b c d := by funext i;fin_cases i <;> rfl
  have p2 : previous v 2=inventory a b (c-1) d := by funext i;fin_cases i <;> rfl
  have p3 : previous v 3=inventory a b c (d-1) := by funext i;fin_cases i <;> rfl
  change (∑ i:Fin 4,if 0<v i then run 4 m (previous v i) else 0)=_
  rw [Fin.sum_univ_four,p0,p1,p2,p3]
  change (if 0<b then _ else 0)+(if 0<a then _ else 0)+(if 0<c then _ else 0)+(if 0<d then _ else 0)=_
  simp only [dp]
  dsimp only [m]
  split_ifs <;> simp_all only [show 0<a → a-1+b+c+d=a+b+c+d-1 by omega,
    show 0<b → a+(b-1)+c+d=a+b+c+d-1 by omega,
    show 0<c → a+b+(c-1)+d=a+b+c+d-1 by omega,
    show 0<d → a+b+c+(d-1)=a+b+c+d-1 by omega] <;> omega
end FourBallot
