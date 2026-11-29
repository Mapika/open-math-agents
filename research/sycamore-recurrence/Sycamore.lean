import OMAStatements.S_oeis_a355476
namespace Sycamore
open OMA.S_oeis_a355476
def u (i : ℕ) := a (i+1)
def seen (x : ℕ) : Prop := ∃ i, u i=x
def recur (x : ℕ) : Prop := ∀ b, ∃ i≥b, u i=x
def visits (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => visits x i + if u i=x then 1 else 0
theorem source_head (i : ℕ) : (terms i).headD 0=u i := by simp [u,a]
theorem terms_step (i : ℕ) : terms (i+1)=u (i+1)::terms i := by
  change next (terms i)::terms i = _; congr 1
theorem visits_terms (x i : ℕ) : visits x (i+1)=(terms i).count x := by
  induction i with
  | zero => simp [visits,terms,u,a,List.count_cons]
  | succ i ih => rw [visits,ih,terms_step i,List.count_cons]; simp only [beq_iff_eq]
theorem successor (i : ℕ) :
  u (i+1)=if visits (u i) (i+1)=1 then (u i).divisors.card else visits (u i) (i+1)*u i := by
  rw [visits_terms]
  change next (terms i) = _
  cases i with
  | zero => rfl
  | succ i => rw [terms_step]; rfl
theorem visits_mono (x : ℕ) : Monotone (visits x) := by
  apply monotone_nat_of_le_succ; intro n; simp only [visits]; omega
theorem visits_pos (x i : ℕ) : 0<visits x i ↔ ∃ j < i, u j=x := by
  induction i with
  | zero => simp [visits]
  | succ i ih =>
    rw [visits]; by_cases h : u i=x
    · simp only [if_pos h]; exact ⟨fun _=>⟨i,by omega,h⟩, fun _=> by omega⟩
    · simp only [if_neg h,Nat.add_zero,ih]
      constructor
      · rintro ⟨j,hj,E⟩; exact ⟨j,by omega,E⟩
      · rintro ⟨j,hj,E⟩
        have hji : j ≠ i := fun e => h (e ▸ E)
        exact ⟨j,by omega,E⟩
theorem first (x : ℕ) (h : seen x) : ∃ i, u i=x ∧ u (i+1)=x.divisors.card := by
  classical
  let i:=Nat.find h
  have eqn : u i=x:=Nat.find_spec h
  have z : visits x i=0 := by
    by_contra! nz
    obtain ⟨j,hj,E⟩ := (visits_pos x i).mp (by omega)
    exact Nat.find_min h hj E
  refine ⟨i,eqn,?_⟩
  rw [successor,eqn]; simp [visits,z,eqn]
theorem unbounded_visits (x : ℕ) (h : recur x) (b : ℕ) : ∃ i, b≤visits x i := by
  induction b with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨i,hi⟩:=ih; obtain ⟨j,hj,E⟩:=h i
    have h' := visits_mono x hj; exact ⟨j+1,by simp only [visits,E,if_true]; omega⟩
theorem reaches_multiple (x k : ℕ) (h : recur x) (hk : 2≤k) : seen (k*x) := by
  classical
  have ex := unbounded_visits x h k
  let i:=Nat.find ex
  have hi : k≤visits x i:=Nat.find_spec ex
  have ip : 0 < i := by
    by_contra! hip
    have iz : i=0 := by omega
    rw [iz] at hi
    change k ≤ 0 at hi
    omega
  obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ip)
  have prev : ¬ k≤visits x j := Nat.find_min ex (show j < i by omega)
  rw [hj] at hi
  simp only [visits] at hi
  split at hi <;> rename_i eqn
  · have c : visits x (j+1)=k := by simp only [visits,eqn,if_true]; omega
    refine ⟨j+1,?_⟩; rw [successor,eqn,c,if_neg (by omega)]
  · omega
theorem backfire (x : ℕ) (h : ∀ B, ∃ y>B, seen y ∧ y.divisors.card=x) : recur x := by
  intro b
  let M:=(Finset.range b).sup u
  obtain ⟨y,hy,hs,hc⟩:=h M
  obtain ⟨i,hi,hi'⟩:=first y hs
  have ib : b ≤ i := by
    by_contra! hh
    have : u i ≤ M := Finset.le_sup (f:=u) (Finset.mem_range.mpr hh)
    omega
  exact ⟨i+1,by omega,hi'.trans hc⟩
theorem recur_iff (x : ℕ) : recur x ↔ Set.Infinite {n : ℕ | 1≤n ∧ a n=x} := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro H b; obtain ⟨j,hj,E⟩:=H b; exact ⟨j+1,⟨by omega,E⟩,by omega⟩
  · intro H b; obtain ⟨j,⟨_,E⟩,hj⟩:=H b; refine ⟨j-1,by omega,?_⟩
    simpa [u,show j-1+1=j by omega] using E
end Sycamore
namespace Sycamore
open Finset
theorem tau_pow {p : ℕ} (hp : p.Prime) (r : ℕ) : (p^r).divisors.card=r+1 := by
  simp [Nat.divisors_prime_pow hp]
theorem positive (i : ℕ) : 0 < u i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [successor]
    have hc : 0 < visits (u i) (i+1) := by simp [visits]
    split
    · exact card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,ih.ne'⟩⟩
    · exact Nat.mul_pos hc ih
theorem recur_propagates (x d : ℕ) (h : recur x) (hd : 0<d) :
    recur (2*(d*x).divisors.card) := by
  obtain ⟨i,_,E⟩:=h 0
  have hx : 0<x := E ▸ positive i
  have hdx : 0<d*x := Nat.mul_pos hd hx
  apply backfire
  intro B
  obtain ⟨p,hp,pp⟩:=Nat.exists_infinite_primes (B+d*x+2)
  have cp : p.Coprime (d*x) := pp.coprime_iff_not_dvd.mpr (fun hh=> by have hle:= Nat.le_of_dvd hdx hh; omega)
  have hcount := cp.card_divisors_mul
  have pc : p.divisors.card=2 := by simpa using tau_pow pp 1
  refine ⟨p*(d*x), by nlinarith [Nat.mul_le_mul_left p hdx], ?_, by rw [hcount,pc]⟩
  rw [←Nat.mul_assoc]
  exact reaches_multiple _ _ h (by nlinarith [Nat.mul_le_mul_left p hd])
theorem divisor_bound (x : ℕ) : x.divisors.card ≤ x/3+2 := by
  have sub : x.divisors ⊆ Icc 1 (x/3) ∪ {x/2,x} := by
    intro d hd
    obtain ⟨dv,hx⟩:=Nat.mem_divisors.mp hd
    have hpos := Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero hx)
    obtain ⟨k,hk⟩:=dv
    by_cases H : 3≤k
    · exact mem_union_left _ (mem_Icc.mpr ⟨hpos,(Nat.le_div_iff_mul_le (by decide)).mpr (by rw [hk];gcongr)⟩)
    · have : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases this with rfl|rfl|rfl <;> simp_all
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ (Icc 1 (x/3)).card + (({x/2,x} : Finset ℕ)).card := card_union_le _ _
    _ ≤ x/3+2 := by
      have h := card_insert_le (x/2) ({x}:Finset ℕ)
      simp at h
      simpa [Nat.card_Icc] using Nat.add_le_add_left h (x/3)
theorem to_power (x : ℕ) (h : recur x) : ∃ r, recur (2^r) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have H := recur_propagates x 1 h (by decide)
    simp only [one_mul] at H
    by_cases large : 13≤x
    · exact ih _ (by have b:=divisor_bound x; omega) H
    · have hx : x≤12 := by omega
      interval_cases x
      · obtain ⟨i,_,E⟩:= h 0; have pos:=positive i; omega
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2, H⟩
      · exact ⟨2,h⟩
      · exact ⟨2, H⟩
      · exact ⟨3,H⟩
      · exact ⟨2, H⟩
      · exact ⟨3,h⟩
      · exact ih 6 (by decide) H
      · exact ⟨3,H⟩
      · exact ⟨2, H⟩
      · exact ⟨4,recur_propagates 12 2 h (by decide)⟩
theorem reached_large {r : ℕ} (h : recur (2^r)) (x : ℕ) (hx : r+2 ≤ x) : seen x := by
  let j:=x-1-r
  have jp : 0<j := by dsimp [j]; omega
  have kh : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (show 0<2 by decide) jp
  have reach := reaches_multiple _ (2^j) h kh
  rw [←pow_add] at reach
  obtain ⟨i,_,hit⟩ := first _ reach
  exact ⟨i+1,hit.trans ((tau_pow Nat.prime_two (j+r)).trans (by dsimp [j]; omega))⟩
theorem universal {r : ℕ} (h : recur (2^r)) (m : ℕ) (hm : 2 ≤ m) : recur m := by
  apply backfire
  intro B
  obtain ⟨p,hp,pp⟩:=Nat.exists_infinite_primes (B+r+2)
  have le : p ≤ p^(m-1) := by
    simpa using Nat.pow_le_pow_right pp.pos (show 1 ≤ m-1 by omega)
  exact ⟨p^(m-1),by omega,reached_large h _ (by omega),(tau_pow pp _).trans (by omega)⟩
end Sycamore
namespace Sycamore
open OMA.S_oeis_a355476 Filter
theorem recurrence_dichotomy :
    (∃ m, Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m}) ↔
    ∀ m : ℕ, 2 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m} := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨r,hr⟩:=to_power m ((recur_iff m).mpr h)
    exact fun k hk=>(recur_iff k).mp (universal hr k hk)
  · intro h; exact ⟨2,h 2 (by decide)⟩
theorem escape_iff :
    Tendsto a atTop atTop ↔ ¬ ∃ m, recur m := by
  rw [tendsto_atTop_atTop]
  constructor
  · rintro H ⟨x,hx⟩
    obtain ⟨b,hb⟩:=H (x+1)
    obtain ⟨i,hi,E⟩:=hx b
    have L:=hb (i+1) (by omega)
    change a (i+1)=x at E
    omega
  · intro H b
    induction b with
    | zero => exact ⟨0,by simp⟩
    | succ b ih =>
      obtain ⟨N,hN⟩:=ih
      have neg : ¬recur b := fun h=>H ⟨b,h⟩
      simp only [recur,not_forall,not_exists,not_and] at neg
      obtain ⟨T,hT⟩:=neg
      refine ⟨max N (T+1),?_⟩
      intro j hj
      have hn := hN j (by omega)
      have ht:=hT (j-1) (by omega)
      have e : j-1+1=j := by omega
      simp only [u,e] at ht
      omega
theorem primes_iff :
    Set.Infinite {p : ℕ | p.Prime ∧ ∃ n, 1 ≤ n ∧ a n=p} ↔
      ∀ m : ℕ, 2 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n=m} := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h
    apply recurrence_dichotomy.mp
    refine ⟨2,(recur_iff 2).mp (backfire 2 ?_)⟩
    intro b
    obtain ⟨p,⟨pp,j,hj,eqn⟩,hb⟩:=h b
    exact ⟨p,hb,⟨j-1,by simpa [u,show j-1+1=j by omega] using eqn⟩,by simpa using tau_pow pp 1⟩
  · intro H b
    obtain ⟨p,hp,pp⟩:=Nat.exists_infinite_primes (b+1)
    obtain ⟨i,⟨hi,E⟩,_⟩:=(H p pp.two_le).exists_gt 0
    exact ⟨p,⟨pp,i,hi,E⟩,by omega⟩
theorem unbounded : ∀ b : ℕ, ∃ n, 1 ≤ n ∧ b<a n := by
  intro b
  by_cases h : ∃ m, recur m
  · obtain ⟨m,hm⟩:=h
    obtain ⟨r,hr⟩:=to_power m hm
    obtain ⟨i,_,E⟩:=universal hr (b+2) (by omega) 0
    exact ⟨i+1,by omega,by change b < u i; omega⟩
  · obtain ⟨N,hN⟩:=tendsto_atTop_atTop.mp (escape_iff.mpr h) (b+1)
    exact ⟨N+1,by omega,by have := hN (N+1) (by omega); omega⟩
end Sycamore
#print axioms Sycamore.recurrence_dichotomy
#print axioms Sycamore.escape_iff
#print axioms Sycamore.primes_iff
#print axioms Sycamore.unbounded
