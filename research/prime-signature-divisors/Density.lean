import OMAStatements.S_oeis_a086469

/-! STATUS: PARTIAL. A largest-prime bound for Murthy’s prime-signature equation.

For any positive cofactor M and any larger prime q, the sum of full-support signature
minima is multiplied by q. The total increases by q times the old full-support sum.
For any nonempty decreasing list of appended primes in a solution, its first and
largest element is at most max (psigma M) (2 * fullSum M), hence at most 2 * M^2.

The definitions of prime signatures and psigma are imported from A086469.
The first three lemmas are from our earlier structural results for Murthy's equation.
-/

namespace Murthy
open OMA.S_oeis_a086469
open scoped BigOperators
open Finset

theorem sig_primeLayer {p r e : ℕ} (hp : p.Prime) (hr : r ≠ 0) (he : e ≠ 0)
    (hpr : ¬p ∣ r) :
    primeSignature (p^e*r) = e ::ₘ primeSignature r := by
  classical
  have hno : p ∉ r.factorization.support := by
    rw [Finsupp.mem_support_iff]
    exact fun h => h (Nat.factorization_eq_zero_of_not_dvd hpr)
  unfold primeSignature
  rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hr, hp.factorization_pow,
    Finsupp.support_add_eq_union, Finsupp.support_single _ he, Finset.singleton_union,
    ← Finset.cons_eq_insert _ _ hno]
  simp only [Finset.cons_val, Multiset.map_cons, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hpr, add_zero]
  congr 1
  apply Multiset.map_congr rfl
  intro u hu
  have hne : p ≠ u := by
    intro heq
    exact hno (heq ▸ hu)
  simp [Finsupp.single_eq_of_ne hne.symm]

noncomputable def rep (n : ℕ) (s : Multiset ℕ) : ℕ :=
  sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}

theorem rep_mem {n : ℕ} {s : Multiset ℕ} (hs : s ∈ n.divisors.image primeSignature) :
    rep n s ∈ n.divisors ∧ primeSignature (rep n s) = s := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hs
  exact Nat.sInf_mem (Set.nonempty_of_mem (show d ∈ {m : ℕ | m ∈ n.divisors ∧ primeSignature m = primeSignature d} from ⟨hd,rfl⟩))

theorem rep_le {n d : ℕ} (hd : d ∈ n.divisors) : rep n (primeSignature d) ≤ d :=
  Nat.sInf_le ⟨hd,rfl⟩

end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset
open Classical

noncomputable def signatures (n : ℕ) := n.divisors.image primeSignature
noncomputable def fullSignatures (n : ℕ) :=
  (signatures n).filter (fun s => s.card = n.primeFactors.card)
noncomputable def fullSum (n : ℕ) := ∑ s ∈ fullSignatures n, rep n s

private theorem card_sig (n : ℕ) : (primeSignature n).card = n.primeFactors.card := by
  simp [primeSignature, Nat.support_factorization]

private theorem card_bound {M : ℕ} {s : Multiset ℕ} (hs : s ∈ signatures M) :
    s.card ≤ M.primeFactors.card := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  rw [card_sig]
  exact card_le_card (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2)

private theorem sig_mul {q r : ℕ} (hq : q.Prime) (hr : r≠0) (hqr : ¬q∣r) :
    primeSignature (q*r) = 1 ::ₘ primeSignature r := by
  simpa using sig_primeLayer (e:=1) hq hr (by decide) hqr

private theorem enumerate {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) {z : ℕ} (hz : z ∈ (q*M).divisors) :
    (∃ d ∈ M.divisors, primeSignature d = primeSignature z ∧ d ≤ z) ∨
    (∃ r ∈ M.divisors, z=q*r ∧ (primeSignature r).card=M.primeFactors.card) := by
  have hqm : ¬q∣M := fun h => (lt_irrefl q) (hl _ (Nat.mem_primeFactors.mpr ⟨hq,h,hm⟩))
  obtain ⟨a,r,ha,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hz).1
  have hr' := Nat.mem_divisors.mpr ⟨hr,hm⟩
  have hr0 := (Nat.pos_of_mem_divisors hr').ne'
  rcases (Nat.dvd_prime hq).mp ha with rfl|rfl
  · exact Or.inl ⟨r,hr',by simp,by simp⟩
  by_cases he : r.primeFactors = M.primeFactors
  · exact Or.inr ⟨r,hr',rfl,by rw [card_sig,he]⟩
  have hsub := Nat.primeFactors_mono hr hm
  obtain ⟨p,hp,hpr⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub he)
  obtain ⟨pp,pm,_⟩ := Nat.mem_primeFactors.mp hp
  have hpr' : ¬p∣r := fun h => hpr (Nat.mem_primeFactors.mpr ⟨pp,h,hr0⟩)
  have hd := (pp.coprime_iff_not_dvd.mpr hpr').mul_dvd_of_dvd_of_dvd pm hr
  exact Or.inl ⟨p*r,Nat.mem_divisors.mpr ⟨hd,hm⟩,by
    rw [sig_mul pp hr0 hpr',sig_mul hq hr0 (fun h => hqm (h.trans hr))],
    Nat.mul_le_mul_right r (hl p hp).le⟩

private theorem adjoin_sig {M q r : ℕ} (hm : M ≠ 0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) (hr : r ∈ M.divisors) :
    primeSignature (q*r) = 1 ::ₘ primeSignature r := by
  apply sig_mul hq (Nat.pos_of_mem_divisors hr).ne'
  intro h
  exact (lt_irrefl q) (hl q (Nat.mem_primeFactors.mpr ⟨hq,h.trans (Nat.mem_divisors.mp hr).1,hm⟩))

private theorem adjoin_card {M q : ℕ} (hm : M ≠ 0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) : (q*M).primeFactors.card = M.primeFactors.card+1 := by
  rw [←card_sig,adjoin_sig hm hq hl (Nat.mem_divisors.mpr ⟨dvd_rfl,hm⟩),Multiset.card_cons,card_sig]

private theorem enumerate_sig {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) :
    signatures (q*M) = signatures M ∪ (fullSignatures M).image (Multiset.cons 1) := by
  ext s
  constructor
  · rintro hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    rcases enumerate hm hq hl hz with ⟨d,hd,he,_⟩|⟨r,hr,rfl,he⟩
    · exact mem_union_left _ (mem_image.mpr ⟨d,hd,he⟩)
    · apply mem_union_right _ (mem_image.mpr ⟨primeSignature r,mem_filter.mpr
        ⟨mem_image_of_mem _ hr,he⟩,(adjoin_sig hm hq hl hr).symm⟩)
  · rintro hs
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
      exact mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans
        (dvd_mul_left M q),mul_ne_zero hq.ne_zero hm⟩)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact mem_image.mpr ⟨q*d,Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left q
        (Nat.mem_divisors.mp hd).1,mul_ne_zero hq.ne_zero hm⟩,adjoin_sig hm hq hl hd⟩

private theorem disjoint_layers (M : ℕ) :
    Disjoint (signatures M) ((fullSignatures M).image (Multiset.cons 1)) := by
  apply Finset.disjoint_left.mpr
  intro s hs hnew
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hnew
  have he := (mem_filter.mp ht).2
  have hle := card_bound hs
  rw [Multiset.card_cons] at hle
  omega

private theorem rep_old {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) {s : Multiset ℕ} (hs : s ∈ signatures M) :
    rep (q*M) s = rep M s := by
  have hn : s ∈ signatures (q*M) := by rw [enumerate_sig hm hq hl]; exact mem_union_left _ hs
  obtain ⟨hz,he⟩ := rep_mem hn
  obtain ⟨hd,he'⟩ := rep_mem hs
  apply le_antisymm
  · have hd' := Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans (dvd_mul_left M q),mul_ne_zero hq.ne_zero hm⟩
    simpa only [he'] using rep_le hd'
  · rcases enumerate hm hq hl hz with ⟨d,hd,hsg,hle⟩|⟨r,hr,heq,hc⟩
    · have h := rep_le hd
      rw [hsg,he] at h
      exact h.trans hle
    · have h := card_bound hs
      rw [←he,heq,adjoin_sig hm hq hl hr,Multiset.card_cons,hc] at h
      omega

private theorem rep_new {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) {s : Multiset ℕ} (hs : s ∈ fullSignatures M) :
    rep (q*M) (1 ::ₘ s) = q * rep M s := by
  have hkeep := (mem_filter.mp hs).1
  have hc := (mem_filter.mp hs).2
  have hn : (1 ::ₘ s) ∈ signatures (q*M) := by
    rw [enumerate_sig hm hq hl]
    exact mem_union_right _ (mem_image_of_mem _ hs)
  obtain ⟨hd,he⟩ := rep_mem hkeep
  obtain ⟨hz,he'⟩ := rep_mem hn
  apply le_antisymm
  · have hd' := Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left q (Nat.mem_divisors.mp hd).1,mul_ne_zero hq.ne_zero hm⟩
    simpa only [adjoin_sig hm hq hl hd,he] using rep_le hd'
  · rcases enumerate hm hq hl hz with ⟨d,hd,hsg,_⟩|⟨r,hr,heq,_⟩
    · have h := card_bound (M:=M) (s:=primeSignature d) (mem_image_of_mem _ hd)
      rw [hsg,he',Multiset.card_cons,hc] at h
      omega
    · rw [heq,adjoin_sig hm hq hl hr,Multiset.cons_inj_right] at he'
      rw [heq]
      apply Nat.mul_le_mul_left
      simpa only [he'] using rep_le hr

private theorem full_image {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) :
    fullSignatures (q*M) = (fullSignatures M).image (Multiset.cons 1) := by
  ext s
  rw [fullSignatures,mem_filter,enumerate_sig hm hq hl,adjoin_card hm hq hl]
  constructor
  · rintro ⟨hs,hc⟩
    rcases mem_union.mp hs with h|h
    · have hb := card_bound h
      omega
    · exact h
  · intro hs
    refine ⟨mem_union_right _ hs,?_⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    rw [Multiset.card_cons,(mem_filter.mp ht).2]

theorem adjoin_largest_prime {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ∀ p ∈ M.primeFactors, p < q) :
    psigma (q*M) = psigma M + q * fullSum M ∧ fullSum (q*M) = q * fullSum M := by
  have sum_new : ∑ t ∈ (fullSignatures M).image (Multiset.cons 1), rep (q*M) t = q * fullSum M := by
    rw [sum_image (fun _ _ _ _ h => (Multiset.cons_inj_right _).mp h),fullSum,Finset.mul_sum]
    exact sum_congr rfl (fun s hs => rep_new hm hq hl hs)
  constructor
  · change ∑ t ∈ signatures (q*M), rep (q*M) t = _ + _
    rw [enumerate_sig hm hq hl,sum_union (disjoint_layers _),sum_new]
    exact congrArg (· + q * fullSum M) (sum_congr rfl (fun s hs => rep_old hm hq hl hs))
  · change ∑ t ∈ fullSignatures (q*M), rep (q*M) t = _
    rwa [full_image hm hq hl]
#print axioms adjoin_largest_prime
end Murthy

namespace Murthy
open OMA.S_oeis_a086469 Finset
open Classical

private theorem psigma_pos {M : ℕ} (hm : M≠0) : 0 < psigma M := by
  have hd := Nat.one_mem_divisors.mpr hm
  have hs : primeSignature 1 ∈ signatures M := mem_image_of_mem _ hd
  have hpos := Nat.pos_of_mem_divisors (rep_mem hs).1
  exact hpos.trans_le (Finset.single_le_sum (fun s (_ : s ∈ signatures M) => Nat.zero_le (rep M s)) hs)

private theorem sq_bound (M : ℕ) : psigma M ≤ M*M := by
  change ∑ s ∈ M.divisors.image primeSignature, rep M s ≤ _
  calc
    _ ≤ ∑ d ∈ M.divisors, rep M (primeSignature d) := sum_image_le_of_nonneg (by simp)
    _ ≤ ∑ d ∈ M.divisors, d := sum_le_sum (fun d h => rep_le h)
    _ ≤ ∑ _d ∈ M.divisors, M := sum_le_sum (fun d h => Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2) (Nat.mem_divisors.mp h).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      have hu : M.divisors ⊆ Finset.Icc 1 M := by
        intro d hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1⟩
      simpa using card_le_card hu

private theorem full_le (M : ℕ) : fullSum M ≤ psigma M := by
  change ∑ s ∈ fullSignatures M, rep M s ≤ ∑ s ∈ signatures M, rep M s
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)

private theorem tail_pos {l : List ℕ} (h : ∀ p ∈ l, Nat.Prime p) : l.prod ≠ 0 :=
  List.prod_ne_zero (fun hp => Nat.not_prime_zero (h _ hp))

private theorem last_large {M q : ℕ} {l : List ℕ} (hm : M≠0) (hpr : ∀ p ∈ l, Nat.Prime p)
    (hq : ∀ p ∈ l, p<q) (hmq : ∀ p ∈ M.primeFactors, p<q) :
    ∀ p ∈ (l.prod*M).primeFactors, p<q := by
  intro p hp
  obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rcases hpp.dvd_mul.mp hd with a|a
  · obtain ⟨r,hr,hdvd⟩ := hpp.prime.exists_mem_multiset_dvd (s := (l : Multiset ℕ)) a
    exact ((Nat.dvd_prime (hpr _ hr)).mp hdvd).elim (fun h => False.elim (hpp.ne_one h))
      (fun h => h ▸ hq r hr)
  · exact hmq _ (Nat.mem_primeFactors.mpr ⟨hpp,a,hm⟩)

private theorem tail_invariant {M : ℕ} (hm : M≠0) (l : List ℕ)
    (pr : ∀ p ∈ l, Nat.Prime p) (dec : l.Pairwise (· > ·))
    (above : ∀ p ∈ l, ∀ r ∈ M.primeFactors, r < p) :
    fullSum (l.prod*M) = l.prod*fullSum M ∧
    psigma (l.prod*M) ≤ l.prod*(max (psigma M) (2*fullSum M)) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hpr : ∀ p ∈ l, Nat.Prime p := fun p h => pr p (List.mem_cons_of_mem _ h)
    have hab : ∀ p ∈ l, ∀ r ∈ M.primeFactors, r<p :=
      fun p h => above p (List.mem_cons_of_mem _ h)
    obtain ⟨hgr,hfr⟩ := ih hpr dec.tail hab
    have hq := pr q List.mem_cons_self
    obtain ⟨hf,hg⟩ := adjoin_largest_prime (mul_ne_zero (tail_pos hpr) hm) hq
      (last_large hm hpr (List.pairwise_cons.mp dec).1 (above q List.mem_cons_self))
    simp only [List.prod_cons, Nat.mul_assoc]
    rw [hg,hgr,hf,hgr]
    refine ⟨rfl,?_⟩
    let B := max (psigma M) (2*fullSum M)
    have h2 := hq.two_le
    have hs : B + q*fullSum M ≤ q*B := by
      have hG : 2*fullSum M ≤ B := le_max_right _ _
      have hgap : fullSum M ≤ B - fullSum M := by omega
      have hmul := Nat.mul_le_mul_right (B-fullSum M) h2
      have hsplit : B = fullSum M + (B-fullSum M) := by omega
      nlinarith only [hmul,hgap,hsplit,congrArg (q * ·) hsplit]
    calc
      _ ≤ l.prod*B + q*(l.prod*fullSum M) := by gcongr
      _ = l.prod*(B+q*fullSum M) := by ring
      _ ≤ l.prod*(q*B) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

/-- If the appended simple prime factors are in descending order, their largest is bounded
solely in terms of the initial cofactor, uniformly in the length of the prime list. -/
theorem largest_appended_prime_bound_by_signature_sums {M q : ℕ} {l : List ℕ} (hm : M≠0)
    (pr : ∀ p ∈ q::l, Nat.Prime p) (dec : (q::l).Pairwise (· > ·))
    (above : ∀ p ∈ q::l, ∀ r ∈ M.primeFactors, r<p)
    (solution : psigma ((q::l).prod*M) = 2*((q::l).prod*M)) : q ≤ max (psigma M) (2*fullSum M) := by
  have hpr : ∀ p ∈ l, Nat.Prime p := fun p h => pr p (List.mem_cons_of_mem _ h)
  have hab : ∀ p ∈ l, ∀ r ∈ M.primeFactors, r<p :=
    fun p h => above p (List.mem_cons_of_mem _ h)
  have hq := pr q List.mem_cons_self
  have hP := tail_pos hpr
  obtain ⟨hg,hf⟩ := tail_invariant hm l hpr dec.tail hab
  have hpos := psigma_pos (mul_ne_zero hP hm)
  obtain ⟨hr,_⟩ := adjoin_largest_prime (mul_ne_zero hP hm) hq
    (last_large hm hpr (List.pairwise_cons.mp dec).1 (above q List.mem_cons_self))
  simp only [List.prod_cons, Nat.mul_assoc] at solution
  rw [hr,hg] at solution
  have eq : psigma (l.prod*M) + (q*l.prod)*fullSum M = (q*l.prod)*(2*M) := by
    nlinarith only [solution]
  have hlt : fullSum M < 2*M := by
    by_contra! H
    have hle := Nat.mul_le_mul_left (q*l.prod) H
    omega
  have hle := Nat.mul_le_mul_left (q*l.prod) (Nat.succ_le_of_lt hlt)
  have qbound : q*l.prod ≤ psigma (l.prod*M) := by
    rw [Nat.mul_succ] at hle
    omega
  exact Nat.le_of_mul_le_mul_right (qbound.trans (hf.trans_eq (Nat.mul_comm _ _))) (Nat.pos_of_ne_zero hP)

theorem largest_appended_prime_bound {M q : ℕ} {l : List ℕ} (hm : M≠0)
    (pr : ∀ p ∈ q::l, Nat.Prime p) (dec : (q::l).Pairwise (· > ·))
    (above : ∀ p ∈ q::l, ∀ r ∈ M.primeFactors, r<p)
    (solution : psigma ((q::l).prod*M) = 2*((q::l).prod*M)) : q ≤ 2*M^2 := by
  apply (largest_appended_prime_bound_by_signature_sums hm pr dec above solution).trans
  apply max_le
  · nlinarith only [sq_bound M]
  · nlinarith only [(full_le M).trans (sq_bound M)]

#print axioms largest_appended_prime_bound
end Murthy

/-! Qualitative density for the exact signature sum, by largest-prime uniqueness, a large-square tail, and Mathlib’s smooth-number bound. -/


namespace Murthy
open Finset Filter OMA.S_oeis_a086469
open scoped Topology Classical

private theorem positive_sig_for_density {m : ℕ} (hm : 0 < m) : 0 < psigma m := by
  have hs : primeSignature 1 ∈ m.divisors.image primeSignature :=
    mem_image_of_mem _ (Nat.one_mem_divisors.mpr hm.ne')
  exact (Nat.pos_of_mem_divisors (rep_mem hs).1).trans_le
    (single_le_sum (f := rep m) (fun _ _ => Nat.zero_le _) hs)

noncomputable def candidate (m : ℕ) := m * (psigma m / (2*m - fullSum m))

private theorem candidate_eq {q m : ℕ} (hm : 0 < m) (hp : q.Prime)
    (hl : ∀ p ∈ m.primeFactors, p < q) (he : psigma (q*m) = 2*(q*m)) :
    candidate m = q*m := by
  have eq := (adjoin_largest_prime hm.ne' hp hl).1.symm.trans he
  have prod : q*(2*m - fullSum m) = psigma m := by
    rw [Nat.mul_sub_left_distrib]
    have : q*(2*m) = 2*(q*m) := by ring
    omega
  have pos : 0 < 2*m-fullSum m := by
    by_contra! hn
    have := positive_sig_for_density hm
    rw [Nat.le_zero.mp hn, Nat.mul_zero] at prod
    omega
  simp [candidate,Nat.div_eq_of_eq_mul_left pos prod.symm,Nat.mul_comm m q]

private def multiples (N d : ℕ) := (range (N+1)).filter fun n => n ≠ 0 ∧ d ∣ n
/-- Test only the cofactor after removing a singly occurring largest prime. -/
def eligible (n : ℕ) : Prop := ∀ (q m : ℕ), q.Prime → 0 < m →
    (∀ p ∈ m.primeFactors, p < q) → q*m = n → candidate m = n

theorem eligible_of_solution {n : ℕ} (hs : psigma n = 2*n) : eligible n := by
  intro q m hp hm hl h
  exact (candidate_eq hm hp hl (by rwa [h])).trans h

private noncomputable def solutions (N : ℕ) := (Icc 1 N).filter eligible

private theorem covering (N Y : ℕ) (hy : 0 < Y) :
    solutions N ⊆ ((Nat.smoothNumbersUpTo N (Y+1)) ∪ (Ioc Y N).biUnion
      (fun p => multiples N (p^2))) ∪ (range (N/Y+1)).image candidate := by
  classical
  intro n hn
  obtain ⟨hi,hs⟩ := mem_filter.mp hn
  obtain ⟨hn0,hnN⟩ := mem_Icc.mp hi
  have hpos : 0<n := hn0
  by_cases smooth : n ∈ Nat.smoothNumbers (Y+1)
  · exact mem_union_left _ (mem_union_left _ (Nat.mem_smoothNumbersUpTo.mpr ⟨hnN,smooth⟩))
  have exc : ∃ p ∈ n.primeFactors, Y < p := by
    by_contra! hh
    apply smooth
    refine ⟨hpos.ne',fun p hp => ?_⟩
    have hpm := (Nat.mem_primeFactorsList hpos.ne').mp hp
    exact Nat.lt_succ_of_le (hh p (Nat.mem_primeFactors.mpr ⟨hpm.1,hpm.2,hpos.ne'⟩))
  obtain ⟨p,hp,hpY⟩ := exc
  let q := n.primeFactors.max' ⟨p,hp⟩
  have hq : q ∈ n.primeFactors := max'_mem ..
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hq
  have hYq : Y < q := hpY.trans_le (le_max' _ p hp)
  by_cases repeated : q^2 ∣ n
  · apply mem_union_left _ (mem_union_right _ _)
    exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hYq,(Nat.le_of_dvd hpos div).trans hnN⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),hpos.ne',repeated⟩⟩
  let m := n/q
  have comp : q*m = n := (Nat.mul_comm ..).trans (Nat.div_mul_cancel div)
  have hm : 0 < m := by by_contra! bad; have := Nat.le_zero.mp bad; simp_all
  have hsmall : ∀ r ∈ m.primeFactors, r<q := by
    intro r hr
    have md : m ∣ n := ⟨q,by rw [Nat.mul_comm]; exact comp.symm⟩
    have le : r≤q := le_max' _ _ (Nat.primeFactors_mono md hpos.ne' hr)
    apply lt_of_le_of_ne le
    rintro rfl
    apply repeated
    obtain ⟨k,hk⟩ := (Nat.mem_primeFactors.mp hr).2.1
    exact ⟨k,by calc n = q*m := comp.symm
                     _ = q^2*k := by rw [hk]; ring⟩
  have hmle : m≤N/Y := (Nat.le_div_iff_mul_le hy).mpr (by
    calc m*Y ≤ m*q := Nat.mul_le_mul_left _ hYq.le
         _ = n := (Nat.mul_comm ..).trans comp
         _ ≤ N := hnN)
  exact mem_union_right _ (mem_image.mpr ⟨m,mem_range.mpr (by omega),
    hs q m prime hm hsmall comp⟩)

private theorem inv_square_sum {Y N : ℕ} (hy : 0<Y) (hn : Y≤N) :
    (∑ p ∈ Ioc Y N, 1/(p:ℝ)^2) ≤ 1/(Y:ℝ) - 1/(N:ℝ) := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ N hn ih =>
    rw [sum_Ioc_succ_top hn]
    have pos : 0 < (N:ℝ) := by exact_mod_cast hy.trans_le hn
    have delta : 1/((N:ℝ)+1)^2 ≤ 1/(N:ℝ) - 1/((N:ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith

private theorem count_bound (N Y : ℕ) (hy : 0<Y) (hn : Y≤N) :
    ((solutions N).card : ℝ) ≤ (2^((Y+1).primesBelow.card):ℕ) * (N.sqrt:ℝ) +
      2*(N:ℝ)/Y + 1 := by
  classical
  let U := (Ioc Y N).biUnion fun p => multiples N (p^2)
  have hb : (U.card:ℝ) ≤ (N:ℝ)/Y := by
    calc
      _ ≤ ((∑ p ∈ Ioc Y N, (multiples N (p^2)).card : ℕ):ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ Ioc Y N, (N:ℝ)*(1/(p:ℝ)^2) := by
        push_cast
        apply sum_le_sum
        intro p _
        rw [show (multiples N (p^2)).card = N/(p^2) from Nat.card_multiples' ..]
        have v := (Nat.cast_div_le (m:=N) (n:=p^2) (α:=ℝ))
        rw [show (((p^2 : ℕ):ℝ)) = (p:ℝ)^2 by exact_mod_cast rfl] at v
        rw [div_eq_mul_one_div] at v
        exact v
      _ ≤ _ := by
        rw [←mul_sum, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left ((inv_square_sum hy hn).trans (sub_le_self _ (by positivity))) (by positivity)
  have hc := (card_le_card (covering N Y hy)).trans (card_union_le ..)
  have hu := card_union_le (Nat.smoothNumbersUpTo N (Y+1)) U
  have hcand := (card_image_le (s:=range (N/Y+1)) (f:=candidate)).trans_eq (card_range _)
  have hs := Nat.smoothNumbersUpTo_card_le N (Y+1)
  have hdiv := (Nat.cast_div_le (m:=N) (n:=Y) (α:=ℝ))
  have total : (solutions N).card ≤ 2^((Y+1).primesBelow.card)*N.sqrt + U.card + (N/Y+1) := by
    exact hc.trans (Nat.add_le_add (hu.trans (Nat.add_le_add_right hs _)) hcand)
  have lifted := Nat.cast_le (α:=ℝ).mpr total
  push_cast at lifted ⊢
  rw [mul_div_assoc]
  linarith only [lifted,hb,hdiv]

theorem eligible_density_zero :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter eligible).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  change Tendsto (fun N : ℕ => ((solutions N).card:ℝ)/(N:ℝ)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨Y,hY⟩ := exists_nat_gt (4/ε)
  have hy' : 0 < (Y:ℝ) := lt_trans (by positivity) hY
  have hy : 0 < Y := Nat.cast_pos.mp hy'
  let D := 2^((Y+1).primesBelow.card)
  filter_upwards [eventually_ge_atTop (max Y ((D*Y)^2))] with N hN
  have nY : Y ≤ N := (Nat.le_max_left ..).trans hN
  have npos : 0 < (N:ℝ) := by exact_mod_cast hy.trans_le nY
  have nlarge : (D*Y)^2 ≤ N := (Nat.le_max_right ..).trans hN
  have hsqrt : D*Y ≤ N.sqrt := Nat.le_sqrt'.mpr nlarge
  have hb : D*N.sqrt*Y ≤ N := by
    calc
      _ = (D*Y)*N.sqrt := by ring
      _ ≤ N.sqrt*N.sqrt := Nat.mul_le_mul_right N.sqrt hsqrt
      _ ≤ N := Nat.sqrt_le N
  have hreal : (D:ℝ)*N.sqrt*(Y:ℝ) ≤ N := by exact_mod_cast hb
  have hsm := (le_div_iff₀ hy').mpr hreal
  have hone : 1 ≤ (N:ℝ)/Y := (one_le_div hy').mpr (by exact_mod_cast nY)
  have hc := count_bound N Y hy nY
  change ((solutions N).card:ℝ) ≤ (D:ℝ)*N.sqrt + 2*(N:ℝ)/Y + 1 at hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ npos).mpr
  have hb' : ((solutions N).card:ℝ) ≤ 4*(N:ℝ)/Y := by
    rw [mul_div_assoc] at hc ⊢
    linarith only [hc,hsm,hone]
  apply hb'.trans_lt
  have he' := (div_lt_iff₀ he).mp hY
  apply (div_lt_iff₀ hy').mpr
  nlinarith only [mul_lt_mul_of_pos_right he' npos]

theorem density_zero :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter fun n => psigma n = 2*n).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => by positivity) _ eligible_density_zero
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr (card_le_card _)
  intro n hn
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1,eligible_of_solution hn.2⟩

#print axioms eligible_density_zero
#print axioms density_zero
end Murthy
