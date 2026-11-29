import OMAStatements.S_oeis_a331784

/-!
Finite counting identities for Gus Wiseman's A331784 and A331912 (OEIS, 2020).
For a fixed prime marking, every eligible integer has a unique atom and an
avoiding cofactor. The atom is 1, a marked prime, or a positive power of a
marked prime, as specified by the rule. Counting by the atom gives an exact
finite cofactor sum for each registered set, including at x = 0.
The proofs use mathlib's fundamental theorem of arithmetic for lists of
prime factors. The avoidance indicator is completely multiplicative; its
prime averages and Euler factors give exact inputs for Wirsing's theorem.
-/
namespace OMA.R_oeis_a331784_R1

open OMA.S_oeis_a331784 Filter Asymptotics
open scoped Classical Topology Asymptotics

private theorem bound (c : ℕ → Finset ℕ → ℕ) {k N} (h : k ∈ build c N) :
    0 < k ∧ k ≤ N := by
  induction N with
  | zero => simp [build] at h
  | succ n ih =>
    simp only [build] at h
    split at h
    · rcases Finset.mem_insert.mp h with rfl | h
      · omega
      · have := ih h; omega
    · have := ih h; omega

private theorem stable (c : ℕ → Finset ℕ → ℕ) {k N} (h : k ≤ N) :
    k ∈ build c N ↔ 0 < k ∧ k ∈ build c k := by
  induction N with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [build]
  | succ n ih =>
    by_cases he : k = n + 1
    · subst k; simp
    · have hh : k ≤ n := by omega
      conv_lhs => rw [build]
      split <;> simp [he, ih hh]

private theorem accept (c : ℕ → Finset ℕ → ℕ) (n : ℕ) :
    (0 < n+1 ∧ n+1 ∈ build c (n+1)) ↔ c (n+1) (build c n) ≤ 1 := by
  have hh : n+1 ∉ build c n := fun h => by have := bound c h; omega
  rw [build]
  split <;> simp_all

private theorem idx_eq (p : ℕ) (hp : p.Prime) :
    p.primeCounting = Nat.count Nat.Prime p + 1 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]

private theorem idx_lt (p : ℕ) (hp : p.Prime) : p.primeCounting < p := by
  have h := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp] at h
  rw [idx_eq p hp]
  omega

private theorem idx_inj {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (h : u.primeCounting = v.primeCounting) : u = v := by
  rw [idx_eq u hu, idx_eq v hv] at h
  exact Nat.count_injective hu hv (by omega)

theorem fixed_mult (n : ℕ) : P1 n ↔ 0 < n ∧ (n.primeFactorsList.filter (fun p => P1 p.primeCounting)).length ≤ 1 := by
  classical
  cases n with
  | zero => simp [P1]
  | succ k =>
    rw [P1, accept]
    simp only [Nat.zero_lt_succ, true_and, cnt1, List.filter_map, List.length_map]
    apply iff_of_eq
    congr 2
    apply List.filter_congr
    intro p hp
    have h := (idx_lt p (Nat.prime_of_mem_primeFactorsList hp)).trans_le
      (Nat.le_of_mem_primeFactorsList hp)
    have hh : p.primeCounting ∈ build cnt1 k ↔ P1 p.primeCounting :=
      stable cnt1 (by omega)
    by_cases hmem : p.primeCounting ∈ build cnt1 k
    · simp [Function.comp_apply, hmem, hh.mp hmem]
    · simp [Function.comp_apply, hmem, mt hh.mpr hmem]

theorem fixed_distinct (n : ℕ) : P2 n ↔ 0 < n ∧ (n.primeFactors.filter (fun p => P2 p.primeCounting)).card ≤ 1 := by
  classical
  cases n with
  | zero => simp [P2]
  | succ k =>
    rw [P2, accept]
    simp only [Nat.zero_lt_succ, true_and, cnt2, Finset.filter_image]
    rw [Finset.card_image_of_injOn]
    · apply iff_of_eq
      congr 2
      apply Finset.filter_congr
      intro p hp
      have h := (idx_lt p (Nat.prime_of_mem_primeFactors hp)).trans_le
        (Nat.le_of_mem_primeFactors hp)
      exact stable cnt2 (by omega)
    · intro u hu v hv he
      exact idx_inj (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hv).1) he

theorem primes_mult {p : ℕ} (hp : p.Prime) : P1 p := by
  classical
  apply (fixed_mult p).2
  refine ⟨hp.pos, ?_⟩
  rw [Nat.primeFactorsList_prime hp]
  exact (List.length_filter_le ..).trans (by simp)

theorem primes_distinct {p : ℕ} (hp : p.Prime) : P2 p := by
  classical
  apply (fixed_distinct p).2
  refine ⟨hp.pos, ?_⟩
  exact (Finset.card_filter_le ..).trans (by simp [hp.primeFactors])

theorem marked_prime_count (P : ℕ → Prop) (h0 : ¬P 0) (x : ℕ) :
    Nat.count (fun p => p.Prime ∧ P p.primeCounting) (x+1) = Nat.count P (x.primeCounting+1) := by
  classical
  induction x with
  | zero => simp [Nat.count_one, h0]
  | succ x ih =>
    rw [Nat.count_succ _ (x+1), ih]
    have hx : (x+1).primeCounting = x.primeCounting + (if (x+1).Prime then 1 else 0) :=
      Nat.count_succ Nat.Prime (x+1)
    by_cases hp : (x+1).Prime
    · simp only [hp, if_true] at hx
      rw [hx, Nat.count_succ P (x.primeCounting+1)]
      simp [hp]
    · simp [hx, hp]

end OMA.R_oeis_a331784_R1

namespace WisemanFactors
open scoped Classical

def Thin (distinct : Bool) (l : List ℕ) : Prop :=
  if distinct then l.toFinset.card ≤ 1 else l.length ≤ 1

def Avoids (M : ℕ → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactorsList, ¬M p

def Atom (M : ℕ → Prop) (distinct : Bool) (d : ℕ) : Prop :=
  d = 1 ∨ ∃ p : ℕ, p.Prime ∧ M p ∧
    (if distinct then ∃ e : ℕ, 0 < e ∧ d = p^e else d=p)

noncomputable def marked (M : ℕ → Prop) (n : ℕ) : List ℕ :=
  n.primeFactorsList.filter (fun p => M p)

def Eligible (M : ℕ → Prop) (distinct : Bool) (n : ℕ) : Prop :=
  0 < n ∧ Thin distinct (marked M n)

private theorem thin_perm {l l' : List ℕ} (h : l.Perm l') (d : Bool) :
    Thin d l ↔ Thin d l' := by
  have ht : l.toFinset = l'.toFinset := by ext; simp [h.mem_iff]
  simp [Thin, ht, h.length_eq]

private theorem atom_of_list {M : ℕ → Prop} {dist : Bool} {l : List ℕ}
    (hp : ∀ p ∈ l, p.Prime ∧ M p) (h : Thin dist l) : Atom M dist l.prod := by
  cases l with
  | nil => exact Or.inl rfl
  | cons p t =>
    have hpm := hp p (by simp)
    refine Or.inr ⟨p, hpm.1, hpm.2, ?_⟩
    cases dist with
    | false =>
      simp [Thin] at h
      simp [h]
    | true =>
      have hh : (p::t).toFinset.card ≤ 1 := h
      have hc : ∀ q ∈ p::t, q=p := fun q hq =>
        Finset.card_le_one.mp hh q (List.mem_toFinset.mpr hq) p (by simp)
      have hr := congrArg List.prod (List.eq_replicate_of_mem hc)
      exact ⟨(p::t).length, by simp, hr.trans (List.prod_replicate ..)⟩

private theorem atom_props {M : ℕ → Prop} {dist : Bool} {d : ℕ} (h : Atom M dist d) :
    0 < d ∧ (∀ p ∈ d.primeFactorsList, M p) ∧ Thin dist d.primeFactorsList := by
  rcases h with rfl | ⟨p, hp, hm, he⟩
  · simp [Thin]
  cases dist with
  | false =>
    change d=p at he
    subst d
    simp [Thin, Nat.primeFactorsList_prime hp, hp.pos, hm]
  | true =>
    obtain ⟨e, he, rfl⟩ := he
    refine ⟨pow_pos hp.pos _, ?_, ?_⟩
    · intro q hq
      rw [hp.primeFactorsList_pow] at hq
      exact (List.eq_of_mem_replicate hq) ▸ hm
    · change (p^e).primeFactorsList.toFinset.card ≤ 1
      rw [hp.primeFactorsList_pow, Finset.card_le_one_iff]
      intro u v hu hv
      exact (List.eq_of_mem_replicate (List.mem_toFinset.mp hu)).trans
        (List.eq_of_mem_replicate (List.mem_toFinset.mp hv)).symm

private theorem normalized {M : ℕ → Prop} {dist : Bool} {d m : ℕ}
    (hd : Atom M dist d) (hm : Avoids M m) :
    (marked M (d*m)).Perm d.primeFactorsList := by
  obtain ⟨hd0, hdall, _⟩ := atom_props hd
  have h := (Nat.perm_primeFactorsList_mul hd0.ne' hm.1.ne').filter (fun p => decide (M p))
  have hmnil : (m.primeFactorsList.filter (fun p => decide (M p))) = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp => by simpa using hm.2 p hp)
  rw [List.filter_append, List.filter_eq_self.mpr (fun p hp => decide_eq_true (hdall p hp)),
    hmnil, List.append_nil] at h
  exact h

theorem eligible_mul {M : ℕ → Prop} {dist : Bool} {d m : ℕ}
    (hd : Atom M dist d) (hm : Avoids M m) : Eligible M dist (d*m) :=
  ⟨Nat.mul_pos (atom_props hd).1 hm.1, (thin_perm (normalized hd hm) _).mpr (atom_props hd).2.2⟩

theorem recover_atom {M : ℕ → Prop} {dist : Bool} {d m : ℕ}
    (hd : Atom M dist d) (hm : Avoids M m) : (marked M (d*m)).prod = d :=
  (normalized hd hm).prod_eq.trans (Nat.prod_primeFactorsList (atom_props hd).1.ne')

theorem decompose {M : ℕ → Prop} {dist : Bool} {n : ℕ} (h : Eligible M dist n) :
    ∃ d m, Atom M dist d ∧ Avoids M m ∧ d*m = n := by
  classical
  let u := marked M n
  let v := n.primeFactorsList.filter (fun p => ¬M p)
  have hu : ∀ p ∈ u, p.Prime ∧ M p := by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hp),
      by simpa only [u, marked, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hp).2⟩
  have hv : ∀ p ∈ v, p.Prime ∧ ¬M p := by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hp),
      by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hp).2⟩
  have hfac : v.Perm v.prod.primeFactorsList :=
    Nat.primeFactorsList_unique rfl fun p hp => (hv p hp).1
  refine ⟨u.prod, v.prod, atom_of_list hu h.2, ⟨?_, ?_⟩, ?_⟩
  · exact Nat.pos_of_ne_zero (List.prod_ne_zero (fun h => (hv 0 h).1.ne_zero rfl))
  · exact fun p hp => (hv p (hfac.mem_iff.mpr hp)).2
  · have hh := List.filter_append_perm (fun p => decide (M p)) n.primeFactorsList
    simpa [u, v, marked, List.prod_append, Nat.prod_primeFactorsList h.1.ne',
      decide_not] using hh.prod_eq

end WisemanFactors

namespace WisemanFactors
open scoped Classical BigOperators

noncomputable def below (P : ℕ → Prop) (x : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter P

private theorem mem_below {P : ℕ → Prop} {x n : ℕ} : n ∈ below P x ↔ n ≤ x ∧ P n := by
  simp [below]

theorem atom_pos {M : ℕ → Prop} {dist : Bool} {d : ℕ} (hd : Atom M dist d) : 0 < d := by
  rcases hd with rfl | ⟨p, hp, _, he⟩
  · decide
  cases dist with
  | false => exact (show d=p from he) ▸ hp.pos
  | true =>
    obtain ⟨e, _, rfl⟩ := he
    exact pow_pos hp.pos _

/-- Count by the marked part, including 1, and by the complementary avoiding cofactor. -/
theorem counted (M : ℕ → Prop) (dist : Bool) (x : ℕ) :
    (below (Eligible M dist) x).card =
      ∑ d ∈ below (Atom M dist) x, (below (Avoids M) (x/d)).card := by
  classical
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun (a : Σ _ : ℕ, ℕ) _ => a.1*a.2)
  · rintro ⟨d,m⟩ h
    obtain ⟨hd,hm⟩ := Finset.mem_sigma.mp h
    obtain ⟨_,hd⟩ := mem_below.mp hd
    obtain ⟨hsize,hm⟩ := mem_below.mp hm
    apply mem_below.mpr
    refine ⟨?_, eligible_mul hd hm⟩
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (atom_pos hd)).mp hsize
  · rintro ⟨d,m⟩ h₁ ⟨e,k⟩ h₂ hmul
    obtain ⟨hd,hm⟩ := Finset.mem_sigma.mp h₁
    obtain ⟨he,hk⟩ := Finset.mem_sigma.mp h₂
    have hde : d=e := (recover_atom (mem_below.mp hd).2 (mem_below.mp hm).2).symm.trans
      ((congrArg (fun v => (marked M v).prod) hmul).trans
        (recover_atom (mem_below.mp he).2 (mem_below.mp hk).2))
    subst e
    have hmk : m=k := Nat.eq_of_mul_eq_mul_left (atom_pos (mem_below.mp hd).2) hmul
    subst k
    rfl
  · intro n hn
    obtain ⟨hn, h⟩ := mem_below.mp hn
    obtain ⟨d,m,hd,hm,rfl⟩ := decompose h
    refine ⟨⟨d,m⟩, Finset.mem_sigma.mpr ⟨mem_below.mpr ⟨?_,hd⟩, mem_below.mpr ⟨?_,hm⟩⟩,rfl⟩
    · exact le_trans (Nat.le_mul_of_pos_right d hm.1) hn
    · apply (Nat.le_div_iff_mul_le (atom_pos hd)).mpr
      simpa only [Nat.mul_comm] using hn

open OMA.S_oeis_a331784 OMA.R_oeis_a331784_R1

private theorem mult_eligible (n : ℕ) :
    Eligible (fun p => P1 p.primeCounting) false n ↔ P1 n := (fixed_mult n).symm

private theorem distinct_eligible (n : ℕ) :
    Eligible (fun p => P2 p.primeCounting) true n ↔ P2 n := by
  rw [fixed_distinct]
  unfold Eligible Thin marked
  simp only [if_true]
  have h : ((n.primeFactorsList.filter (fun p => decide (P2 p.primeCounting))).toFinset)
      = n.primeFactors.filter (fun p => P2 p.primeCounting) := by
    ext p
    simp
  rw [h]

theorem count_mult (x : ℕ) : Nat.count P1 (x+1) =
    ∑ d ∈ below (Atom (fun p => P1 p.primeCounting) false) x,
      Nat.count (Avoids (fun p => P1 p.primeCounting)) (x/d+1) := by
  have h := counted (fun p => P1 p.primeCounting) false x
  rw [funext (fun n => propext (mult_eligible n))] at h
  simpa only [Nat.count_eq_card_filter_range, below] using h

theorem count_distinct (x : ℕ) : Nat.count P2 (x+1) =
    ∑ d ∈ below (Atom (fun p => P2 p.primeCounting) true) x,
      Nat.count (Avoids (fun p => P2 p.primeCounting)) (x/d+1) := by
  have h := counted (fun p => P2 p.primeCounting) true x
  rw [funext (fun n => propext (distinct_eligible n))] at h
  simpa only [Nat.count_eq_card_filter_range, below] using h

end WisemanFactors

namespace WisemanFactors

theorem unique_decomposition {M : ℕ → Prop} {dist : Bool} {n : ℕ} (h : Eligible M dist n) :
    ∃! c : ℕ × ℕ, Atom M dist c.1 ∧ Avoids M c.2 ∧ c.1*c.2=n := by
  obtain ⟨d,m,hd,hm,rfl⟩ := decompose h
  refine ⟨(d,m), ⟨hd,hm,rfl⟩, ?_⟩
  rintro ⟨e,k⟩ ⟨he,hk,hprod⟩
  change e*k=d*m at hprod
  have heq : e=d := (recover_atom he hk).symm.trans
    ((congrArg (fun v => (marked M v).prod) hprod).trans (recover_atom hd hm))
  subst e
  obtain rfl := Nat.eq_of_mul_eq_mul_left (atom_pos hd) hprod
  rfl

end WisemanFactors

namespace WisemanFactors
open scoped Classical BigOperators

noncomputable def B (M : ℕ → Prop) (x : ℕ) : ℕ := Nat.count (Avoids M) (x+1)

theorem B_zero (M : ℕ → Prop) : B M 0 = 0 := by simp [B, Nat.count_one, Avoids]

private theorem nonunit_pos {M : ℕ → Prop} {dist : Bool} {d : ℕ}
    (h : ∃ p : ℕ, p.Prime ∧ M p ∧
      (if dist then ∃ e : ℕ, 0 < e ∧ d=p^e else d=p)) : 1<d := by
  obtain ⟨p, hp, hm, he⟩ := h
  cases dist with
  | false => exact (show d=p from he) ▸ hp.one_lt
  | true =>
    obtain ⟨e, he, rfl⟩ := he
    exact hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)

private theorem split_atom (M : ℕ → Prop) (dist : Bool) (x : ℕ) :
    ∑ d ∈ below (Atom M dist) x, B M (x/d) = B M x +
    ∑ d ∈ below (fun d => ∃ p : ℕ, p.Prime ∧ M p ∧
      (if dist then ∃ e : ℕ, 0<e ∧ d=p^e else d=p)) x, B M (x/d) := by
  let Q := fun d => ∃ p : ℕ, p.Prime ∧ M p ∧
    (if dist then ∃ e : ℕ, 0<e ∧ d=p^e else d=p)
  by_cases hx : x=0
  · subst x
    simp [B_zero]
  · have eqf : below (Atom M dist) x = insert 1 (below Q x) := by
      ext d
      simp only [below, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Atom]
      change (d<x+1 ∧ (d=1 ∨ Q d)) ↔ d=1 ∨ (d<x+1 ∧ Q d)
      by_cases hd : d=1
      · subst d; simp; omega
      · simp [hd]
    have hnot : 1 ∉ below Q x := by
      intro h
      have hq := (Finset.mem_filter.mp h).2
      exact Nat.lt_irrefl 1 (nonunit_pos hq)
    rw [eqf, Finset.sum_insert hnot, Nat.div_one]

open OMA.S_oeis_a331784

theorem mult_prime_sum (x : ℕ) :
    Nat.count P1 (x+1) = B (fun p => P1 p.primeCounting) x +
      ∑ p ∈ x.primesLE.filter (fun p => P1 p.primeCounting),
        B (fun p => P1 p.primeCounting) (x/p) := by
  let M := fun p : ℕ => P1 p.primeCounting
  change Nat.count P1 (x+1) = B M x + ∑ p ∈ x.primesLE.filter M, B M (x/p)
  rw [count_mult]
  change (∑ d ∈ below (Atom M false) x, B M (x/d)) = _
  rw [split_atom]
  congr 2
  ext d
  simp [below, Nat.mem_primesLE, and_assoc]

private theorem power_sum (M : ℕ → Prop) (x : ℕ) :
    ∑ d ∈ below (fun d => ∃ p : ℕ, p.Prime ∧ M p ∧ ∃ e : ℕ, 0<e ∧ d=p^e) x, B M (x/d) =
    ∑ p ∈ x.primesLE.filter M,
      ∑ e ∈ (Finset.Icc 1 x).filter (fun e => p^e ≤ x), B M (x/(p^e)) := by
  classical
  rw [Finset.sum_sigma' (x.primesLE.filter M) (fun p => (Finset.Icc 1 x).filter (fun e => p^e ≤ x)) (fun p e => B M (x/(p^e)))]
  symm
  apply Finset.sum_bij (fun (a : Σ _ : ℕ, ℕ) _ => a.1^a.2)
  · rintro ⟨p,e⟩ h
    obtain ⟨hp,he⟩ := Finset.mem_sigma.mp h
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨he,hte⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp at hte ⊢; omega),
      p,(Nat.mem_primesLE.mp hp).2,hm,e,(Finset.mem_Icc.mp he).1,rfl⟩
  · rintro ⟨p,e⟩ h₁ ⟨q,f⟩ h₂ heq
    obtain ⟨hp,he⟩ := Finset.mem_sigma.mp h₁
    obtain ⟨hq,hf⟩ := Finset.mem_sigma.mp h₂
    have hpp := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hqp := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    have he0 : 0<e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    change p^e=q^f at heq
    have hdiv : p ∣ q^f := heq ▸ dvd_pow_self p he0.ne'
    have hpq : p=q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hdiv)
    subst q
    obtain rfl := Nat.pow_right_injective hpp.two_le heq
    rfl
  · intro d hd
    obtain ⟨hx,p,hp,hm,e,he,rfl⟩ := Finset.mem_filter.mp hd
    have hx' := Finset.mem_range.mp hx
    have hp' := Nat.le_self_pow he.ne' p
    have he' : e < p^e := Nat.lt_pow_self hp.one_lt
    exact ⟨⟨p,e⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨by dsimp; omega,hp⟩,hm⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨he,by dsimp; omega⟩,by dsimp; omega⟩⟩, rfl⟩
  · rintro ⟨p,e⟩ h; rfl

theorem distinct_prime_sum (x : ℕ) :
    Nat.count P2 (x+1) = B (fun p => P2 p.primeCounting) x +
      ∑ p ∈ x.primesLE.filter (fun p => P2 p.primeCounting),
        ∑ e ∈ (Finset.Icc 1 x).filter (fun e => p^e ≤ x),
          B (fun p => P2 p.primeCounting) (x/(p^e)) := by
  let M := fun p : ℕ => P2 p.primeCounting
  rw [count_distinct]
  change (∑ d ∈ below (Atom M true) x, B M (x/d)) = _
  exact (split_atom M true x).trans (congrArg (B M x + ·) (power_sum M x))

end WisemanFactors

namespace WisemanFactors
open scoped Classical BigOperators

theorem avoids_one (M : ℕ → Prop) : Avoids M 1 := by simp [Avoids]

theorem avoids_mul (M : ℕ → Prop) (a b : ℕ) :
    Avoids M (a*b) ↔ Avoids M a ∧ Avoids M b := by
  by_cases ha : a=0
  · simp [ha,Avoids]
  by_cases hb : b=0
  · simp [hb,Avoids]
  simp only [Avoids, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb,
    Nat.pos_of_ne_zero (Nat.mul_ne_zero ha hb), true_and,
    Nat.mem_primeFactorsList_mul ha hb]
  grind

/-- The completely multiplicative, nonnegative indicator to which Wirsing's theorem applies. -/
noncomputable def avoidWeight (M : ℕ → Prop) : ℕ →*₀ ℝ where
  toFun := fun n => if Avoids M n then 1 else 0
  map_zero' := by simp [Avoids]
  map_one' := by simp [avoids_one]
  map_mul' := by
    intro a b
    rw [avoids_mul]
    by_cases ha : Avoids M a <;> by_cases hb : Avoids M b <;> simp [ha,hb]

theorem avoidWeight_prime {M : ℕ → Prop} {p : ℕ} (hp : p.Prime) :
    avoidWeight M p = if M p then 0 else 1 := by
  have h : Avoids M p ↔ ¬ M p := by simp [Avoids, hp.pos, Nat.primeFactorsList_prime hp]
  change (if Avoids M p then (1:ℝ) else 0) = _
  rw [h]
  by_cases hm : M p <;> simp [hm]

theorem avoidWeight_bounds (M : ℕ → Prop) (n : ℕ) :
    0 ≤ avoidWeight M n ∧ avoidWeight M n ≤ 1 := by
  change 0 ≤ (if Avoids M n then (1:ℝ) else 0) ∧ _
  by_cases h : Avoids M n <;> simp [avoidWeight,h]

theorem avoidWeight_sum (M : ℕ → Prop) (x : ℕ) :
    (∑ n ∈ Finset.range (x+1), avoidWeight M n) = (Nat.count (Avoids M) (x+1) : ℝ) := by
  simp [avoidWeight, Nat.count_eq_card_filter_range]

open OMA.R_oeis_a331784_R1

theorem avoidWeight_prime_sum (P : ℕ → Prop) (h0 : ¬P 0) (x : ℕ) :
    (∑ p ∈ x.primesLE, avoidWeight (fun q => P q.primeCounting) p) =
      (x.primeCounting : ℝ) - Nat.count P (x.primeCounting+1) := by
  classical
  have he : ∑ p ∈ x.primesLE, avoidWeight (fun q => P q.primeCounting) p =
      ∑ p ∈ x.primesLE, (if P p.primeCounting then (0:ℝ) else 1) :=
    Finset.sum_congr rfl fun p hp => avoidWeight_prime (Nat.mem_primesLE.mp hp).2
  have hadd := Finset.card_filter_add_card_filter_not (s:=x.primesLE) (fun p => P p.primeCounting)
  have hc : (x.primesLE.filter (fun p => P p.primeCounting)).card =
      Nat.count P (x.primeCounting+1) := by
    rw [← marked_prime_count P h0, Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp [Nat.mem_primesLE, and_assoc]
  rw [he, Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hx := Nat.primesLE_card_eq_primeCounting x
  rw [hc, hx] at hadd
  exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast (Nat.add_comm ..).trans hadd))

end WisemanFactors

namespace WisemanFactors
open scoped Classical BigOperators

/-- The Euler factor for the completely multiplicative avoidance indicator. -/
theorem avoidance_euler_factor (M : ℕ → Prop) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, avoidWeight M (p^e) / (p:ℝ)^e =
      if M p then 1 else (1-(p:ℝ)⁻¹)⁻¹ := by
  have hl : 0 ≤ avoidWeight M p / (p:ℝ) := div_nonneg (avoidWeight_bounds M p).1 (by positivity)
  have hu : avoidWeight M p / (p:ℝ) < 1 := by
    apply (div_lt_one (by exact_mod_cast hp.pos : (0:ℝ)<p)).mpr
    exact (avoidWeight_bounds M p).2.trans_lt (by exact_mod_cast hp.one_lt)
  calc ∑' e : ℕ, avoidWeight M (p^e) / (p:ℝ)^e =
      ∑' e : ℕ, (avoidWeight M p / (p:ℝ))^e := by simp [div_pow]
    _ = _ := by
      rw [tsum_geometric_of_lt_one hl hu, avoidWeight_prime hp]
      by_cases hm : M p <;> simp [hm,one_div]

/-- Wirsing's full finite Euler product, separated into the ordinary Mertens product
and the factors at the marked primes. -/
theorem avoidance_euler_product (M : ℕ → Prop) (x : ℕ) :
    (∏ p ∈ x.primesLE, ∑' e : ℕ, avoidWeight M (p^e) / (p:ℝ)^e) =
      (∏ p ∈ x.primesLE, (1-(p:ℝ)⁻¹)⁻¹) *
      ∏ p ∈ x.primesLE.filter M, (1-(p:ℝ)⁻¹) := by
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  rw [avoidance_euler_factor M hprime]
  by_cases hm : M p
  · have hp' : 1 < (p:ℝ) := by exact_mod_cast hprime.one_lt
    have hn : (1:ℝ) - (p:ℝ)⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')).ne'
    simp [hm, hn]
  · simp [hm]

end WisemanFactors

namespace WisemanFactors
open Filter OMA.R_oeis_a331784_R1
open scoped Classical BigOperators Topology

theorem prime_average (P : ℕ → Prop) (h0 : ¬P 0)
    (thin : Tendsto (fun n : ℕ => (Nat.count P (n+1) : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, avoidWeight (fun q => P q.primeCounting) p)
      / n.primeCounting) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (thin.comp Nat.tendsto_primeCounting)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, avoidWeight_prime_sum P h0, sub_div]
  rw [div_self (by exact_mod_cast hn.ne' : (n.primeCounting:ℝ) ≠ 0)]

private theorem mark_sum_bound (P : ℕ → Prop) (h0 : ¬P 0) (n : ℕ) :
    (∑ p ∈ n.primesLE.filter (fun p => P p.primeCounting), Real.log p) ≤
       (Nat.count P (n.primeCounting+1):ℝ) * Real.log n := by
  have hc : (n.primesLE.filter (fun p => P p.primeCounting)).card = Nat.count P (n.primeCounting+1) := by
    rw [← marked_prime_count P h0, Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp [Nat.mem_primesLE, and_assoc]
  rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
  exact Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hle)

/-- Relative density zero among all integers is enough for the marked-index prime loss to
be negligible in the logarithmically weighted prime average required by Wirsing. -/
theorem weighted_prime_average (P : ℕ → Prop) (h0 : ¬P 0)
    (thin : Tendsto (fun n : ℕ => (Nat.count P (n+1) : ℝ)/n) atTop (𝓝 0))
    (pnt : Tendsto (fun n : ℕ => (n.primeCounting:ℝ)*Real.log n/n) atTop (𝓝 1))
    (cheb : Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, Real.log p)/n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ =>
      (∑ p ∈ n.primesLE, avoidWeight (fun q => P q.primeCounting) p * Real.log p)/n)
      atTop (𝓝 1) := by
  let loss (n : ℕ) := ∑ p ∈ n.primesLE.filter (fun p => P p.primeCounting), Real.log p
  have hupper := (thin.comp Nat.tendsto_primeCounting).mul pnt
  rw [zero_mul] at hupper
  have hzero : Tendsto (fun n : ℕ => loss n / n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hupper
    · filter_upwards with n
      apply div_nonneg _ (by positivity)
      apply Finset.sum_nonneg
      intro p hp
      have := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_lt
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1≤p))
    · filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with n hn
      have ne : (n.primeCounting:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      calc loss n / n ≤ ((Nat.count P (n.primeCounting+1):ℝ) * Real.log n) / n :=
            div_le_div_of_nonneg_right (mark_sum_bound P h0 n) (by positivity)
        _ = _ := by simp only [Function.comp_apply]; field_simp
  have h := cheb.sub hzero
  rw [sub_zero] at h
  apply h.congr
  intro n
  rw [← sub_div]
  congr 1
  unfold loss
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [avoidWeight_prime (Nat.mem_primesLE.mp hp).2]
  by_cases hm : P p.primeCounting <;> simp [hm]

end WisemanFactors
