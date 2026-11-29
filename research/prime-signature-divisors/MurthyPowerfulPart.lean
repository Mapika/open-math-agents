import MurthyLargestPrime

/-! STATUS: PARTIAL. Arbitrarily interleaved simple primes in Murthy's signature-divisor sum. -/
namespace Murthy.Core
open OMA.S_oeis_a086469 Finset
open Classical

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
    (hl : ¬ q ∣ M) {z : ℕ} (hz : z ∈ (q*M).divisors) :
    (∃ d ∈ M.divisors, primeSignature d = primeSignature z) ∨
    (∃ r ∈ M.divisors, z=q*r ∧ (primeSignature r).card=M.primeFactors.card) := by
  obtain ⟨a,r,ha,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hz).1
  have hr' := Nat.mem_divisors.mpr ⟨hr,hm⟩
  have hr0 := (Nat.pos_of_mem_divisors hr').ne'
  rcases (Nat.dvd_prime hq).mp ha with rfl|rfl
  · exact Or.inl ⟨r,hr',by simp⟩
  by_cases he : r.primeFactors = M.primeFactors
  · exact Or.inr ⟨r,hr',rfl,by rw [card_sig,he]⟩
  have hsub := Nat.primeFactors_mono hr hm
  obtain ⟨p,hp,hpr⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub he)
  obtain ⟨pp,pm,_⟩ := Nat.mem_primeFactors.mp hp
  have hpr' : ¬p∣r := fun h => hpr (Nat.mem_primeFactors.mpr ⟨pp,h,hr0⟩)
  have hd := (pp.coprime_iff_not_dvd.mpr hpr').mul_dvd_of_dvd_of_dvd pm hr
  exact Or.inl ⟨p*r,Nat.mem_divisors.mpr ⟨hd,hm⟩,by
    rw [sig_mul pp hr0 hpr',sig_mul hq hr0 (fun h => hl (h.trans hr))]⟩

private theorem adjoin_sig {M q r : ℕ} (hq : q.Prime)
    (hl : ¬ q ∣ M) (hr : r ∈ M.divisors) :
    primeSignature (q*r) = 1 ::ₘ primeSignature r := by
  apply sig_mul hq (Nat.pos_of_mem_divisors hr).ne'
  intro h
  exact hl (h.trans (Nat.mem_divisors.mp hr).1)

private theorem adjoin_card {M q : ℕ} (hm : M ≠ 0) (hq : q.Prime)
    (hl : ¬ q ∣ M) : (q*M).primeFactors.card = M.primeFactors.card+1 := by
  rw [←card_sig,adjoin_sig hq hl (Nat.mem_divisors.mpr ⟨dvd_rfl,hm⟩),Multiset.card_cons,card_sig]

private theorem enumerate_sig {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ¬ q ∣ M) :
    signatures (q*M) = signatures M ∪ (fullSignatures M).image (Multiset.cons 1) := by
  ext s
  constructor
  · rintro hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    rcases enumerate hm hq hl hz with ⟨d,hd,he⟩|⟨r,hr,rfl,he⟩
    · exact mem_union_left _ (mem_image.mpr ⟨d,hd,he⟩)
    · apply mem_union_right _ (mem_image.mpr ⟨primeSignature r,mem_filter.mpr
        ⟨mem_image_of_mem _ hr,he⟩,(adjoin_sig hq hl hr).symm⟩)
  · rintro hs
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
      exact mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans
        (dvd_mul_left M q),mul_ne_zero hq.ne_zero hm⟩)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
      exact mem_image.mpr ⟨q*d,Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left q
        (Nat.mem_divisors.mp hd).1,mul_ne_zero hq.ne_zero hm⟩,adjoin_sig hq hl hd⟩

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
    {s : Multiset ℕ} (hs : s ∈ signatures M) :
    rep (q*M) s ≤ rep M s := by
  obtain ⟨hd,he⟩ := rep_mem hs
  have hmem := Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans (dvd_mul_left M q),mul_ne_zero hq.ne_zero hm⟩
  simpa only [he] using rep_le hmem

private theorem rep_new {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ¬ q ∣ M) {s : Multiset ℕ} (hs : s ∈ fullSignatures M) :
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
    simpa only [adjoin_sig hq hl hd,he] using rep_le hd'
  · rcases enumerate hm hq hl hz with ⟨d,hd,hsg⟩|⟨r,hr,heq,_⟩
    · have h := card_bound (M:=M) (s:=primeSignature d) (mem_image_of_mem _ hd)
      rw [hsg,he',Multiset.card_cons,hc] at h
      omega
    · rw [heq,adjoin_sig hq hl hr,Multiset.cons_inj_right] at he'
      rw [heq]
      apply Nat.mul_le_mul_left
      simpa only [he'] using rep_le hr

private theorem full_image {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ¬ q ∣ M) :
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

theorem adjoin_arbitrary_prime {q M : ℕ} (hm : M≠0) (hq : q.Prime)
    (hl : ¬ q ∣ M) :
    psigma (q*M) ≤ psigma M + q * fullSum M ∧ fullSum (q*M) = q * fullSum M := by
  have sum_new : ∑ t ∈ (fullSignatures M).image (Multiset.cons 1), rep (q*M) t = q * fullSum M := by
    rw [sum_image (fun _ _ _ _ h => (Multiset.cons_inj_right _).mp h),fullSum,Finset.mul_sum]
    exact sum_congr rfl (fun s hs => rep_new hm hq hl hs)
  constructor
  · change ∑ t ∈ signatures (q*M), rep (q*M) t ≤ _ + _
    rw [enumerate_sig hm hq hl,sum_union (disjoint_layers _),sum_new]
    exact Nat.add_le_add_right (sum_le_sum (fun s hs => rep_old hm hq hs)) _
  · change ∑ t ∈ fullSignatures (q*M), rep (q*M) t = _
    rwa [full_image hm hq hl]
#print axioms adjoin_arbitrary_prime

private theorem prod_fresh {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {q H : ℕ} (hq : q.Prime) (hfree : q ∉ s) (hbase : ¬q ∣ H) :
    ¬ q ∣ (∏ p ∈ s, p)*H := by
  intro h
  rcases hq.dvd_mul.mp h with h|h
  · obtain ⟨r,hr,hd⟩ := hq.prime.exists_mem_finset_dvd h
    rcases (Nat.dvd_prime (hs _ hr)).mp hd with h1|he
    · exact hq.ne_one h1
    · exact hfree (he ▸ hr)
  · exact hbase h

private theorem finite_products {H : ℕ} (hH : H≠0) (s : Finset ℕ)
    (pr : ∀ p ∈ s, Nat.Prime p) (free : ∀ p ∈ s, ¬p ∣ H) :
    fullSum ((∏ p ∈ s, p)*H) = (∏ p ∈ s, p)*fullSum H ∧
    psigma ((∏ p ∈ s, p)*H) ≤ (∏ p ∈ s, p)*max (psigma H) (2*fullSum H) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p h => pr p (mem_insert_of_mem h)
    have hfr : ∀ p ∈ s, ¬p ∣ H := fun p h => free p (mem_insert_of_mem h)
    obtain ⟨hg,hf⟩ := ih hpr hfr
    have hp := pr q (mem_insert_self ..)
    have hpos := Finset.prod_pos (fun p h => (hpr p h).pos)
    obtain ⟨hf',hg'⟩ := adjoin_arbitrary_prime (mul_ne_zero hpos.ne' hH) hp
      (prod_fresh hpr hp hq (free q (mem_insert_self ..)))
    rw [prod_insert hq,mul_assoc,hg',hg]
    refine ⟨by ring,?_⟩
    rw [hg] at hf'
    let B := max (psigma H) (2*fullSum H)
    have hs : B + q*fullSum H ≤ q*B := by
      have hG : 2*fullSum H ≤ B := le_max_right _ _
      have hgap : fullSum H ≤ B-fullSum H := by omega
      have hmul := Nat.mul_le_mul_right (B-fullSum H) hp.two_le
      have hsplit : B = fullSum H + (B-fullSum H) := by omega
      nlinarith only [hmul,hgap,hsplit,congrArg (q * ·) hsplit]
    calc
      _ ≤ _ := hf'
      _ ≤ (∏ p ∈ s,p)*B + q*((∏ p ∈ s,p)*fullSum H) := Nat.add_le_add_right hf _
      _ = (∏ p ∈ s,p)*(B+q*fullSum H) := by ring
      _ ≤ (∏ p ∈ s,p)*(q*B) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

theorem arbitrary_squarefree_extension {H P : ℕ} (hH : H≠0) (sq : Squarefree P) (cop : P.Coprime H) :
    fullSum (P*H) = P*fullSum H ∧ psigma (P*H) ≤ P*max (psigma H) (2*fullSum H) := by
  have hpr : ∀ p ∈ P.primeFactors, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hf : ∀ p ∈ P.primeFactors, ¬p ∣ H := fun _ h =>
    (hpr _ h).coprime_iff_not_dvd.mp (cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h))
  simpa [Nat.prod_primeFactors_of_squarefree sq] using finite_products hH P.primeFactors hpr hf

private theorem full_lt {n : ℕ} (hn : 1<n) : fullSum n < psigma n := by
  have hu : primeSignature 1 ∈ signatures n := mem_image_of_mem _ (Nat.one_mem_divisors.mpr (by omega))
  have hnon : 0 < n.primeFactors.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun h => by rcases Nat.primeFactors_eq_empty.mp h with he|he <;> omega))
  have hmiss : primeSignature 1 ∉ fullSignatures n := by
    intro hs
    have hc := (mem_filter.mp hs).2
    simp [primeSignature] at hc
    omega
  exact sum_lt_sum_of_subset (filter_subset _ _) hu hmiss (Nat.pos_of_mem_divisors (rep_mem hu).1)
    (fun _ _ _ => Nat.zero_le _)

private theorem solution_big {n : ℕ} (hn : n≠0) (eq : psigma n = 2*n) : 1<n := by
  by_contra! h
  have : n=1 := by omega
  subst n
  have hval : psigma 1=1 := by
    simp [psigma, primeSignature]
    rw [show {d : ℕ | d=1 ∧ (d=0 ∨ d=1)} = {1} by
      ext d
      simp
      omega,csInf_singleton]
  omega

/-- Each prime in any coprime squarefree factor of a solution is individually bounded
by the remaining cofactor. No ordering or powerfulness assumption is required. -/
theorem squarefree_factor_bound {H P : ℕ} (hH : H≠0) (sq : Squarefree P) (cop : P.Coprime H)
    (solution : psigma (P*H)=2*(P*H)) :
    fullSum H < 2*H ∧ ∀ q, q.Prime → q ∣ P →
      q*(2*H-fullSum H) ≤ max (psigma H) (2*fullSum H) := by
  have hg := (arbitrary_squarefree_extension hH sq cop).1
  have hlt := full_lt (solution_big (mul_ne_zero sq.ne_zero hH) solution)
  rw [hg,solution] at hlt
  have hgap : fullSum H < 2*H := by
    by_contra! h
    have := Nat.mul_le_mul_left P h
    nlinarith only [this,hlt]
  refine ⟨hgap,?_⟩
  intro q hq hd
  obtain ⟨R,hE⟩ := hd
  subst P
  have hsq := squarefree_mul_iff.mp sq
  have hpr : R.Coprime H := cop.coprime_dvd_left (dvd_mul_left R q)
  have hnq : ¬q∣R := hq.coprime_iff_not_dvd.mp (Nat.coprime_iff_isRelPrime.mpr hsq.1)
  have hnqH : ¬q∣H := hq.coprime_iff_not_dvd.mp (cop.coprime_dvd_left (dvd_mul_right q R))
  obtain ⟨hgr,hfr⟩ := arbitrary_squarefree_extension hH hsq.2.2 hpr
  have hstep := (adjoin_arbitrary_prime (mul_ne_zero hsq.2.2.ne_zero hH) hq
    (fun h => (hq.dvd_mul.mp h).elim hnq hnqH)).1
  rw [hgr,←Nat.mul_assoc,solution] at hstep
  have hle := hstep.trans (Nat.add_le_add_right hfr _)
  have heq : (2*H-fullSum H)+fullSum H = 2*H := by omega
  apply Nat.le_of_mul_le_mul_right (c:=R)
  · nlinarith only [hle, congrArg ((q*R)*·) heq]
  · exact Nat.pos_of_ne_zero hsq.2.2.ne_zero
/-- For a fixed positive cofactor, all coprime squarefree extensions solving the equation
form a finite set, including extensions whose prime factors interleave those of the cofactor. -/
theorem finite_squarefree_extensions (H : ℕ) (hH : H≠0) :
    {P : ℕ | Squarefree P ∧ P.Coprime H ∧ psigma (P*H)=2*(P*H)}.Finite := by
  let K := max (psigma H) (2*fullSum H) / (2*H-fullSum H)
  let A := Finset.Icc 1 K
  apply (Set.finite_le_nat (∏ r ∈ A,r)).subset
  rintro P ⟨sq,cop,solution⟩
  obtain ⟨hgap,hq⟩ := squarefree_factor_bound hH sq cop solution
  have sub : P.primeFactors ⊆ A := by
    intro q h
    have hp := Nat.prime_of_mem_primeFactors h
    exact mem_Icc.mpr ⟨hp.pos,(Nat.le_div_iff_mul_le (by omega)).mpr (hq q hp (Nat.dvd_of_mem_primeFactors h))⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) sub
  rw [Nat.prod_primeFactors_of_squarefree sq] at hd
  exact Nat.le_of_dvd (Finset.prod_pos (fun r h => (mem_Icc.mp h).1)) hd

#print axioms squarefree_factor_bound
#print axioms finite_squarefree_extensions
end Murthy.Core
