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
