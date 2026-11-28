import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4

/-! STATUS: PARTIAL

For the quotient step of Erdős 1052, at dyadic index k = 0 each
candidate odd exponent d has at most one plus the core's count
of odd prime factors that are 0 or 2 modulo 3, counted with multiplicity,
among its own factors in those classes. At positive index this bound
applies to the quotient. At index zero, bounding prime sizes suffices
when d has no prime factor congruent to 1 modulo 3.

The parent of @Pixelstorm44 introduced the marked multiplicative tests.
The two geometric quotient lemmas below are from Théo Studer's PR 35627,
which used the quotient congruence and bounded-list product method for the special core 3¹¹.
The three finiteness and prime-bound hypotheses remain open.
-/

-- Credit: @mapika
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

private lemma odd_power_mod_three (x k : ℕ) (hx : x%3=2) : x^(2*k+1)%3=2 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add, Nat.mul_mod, ih]
    have h2 : x^2%3=1 := by rw [Nat.pow_mod,hx]
    rw [h2]

/-- For odd r and x ≡ −1 modulo three, the odd geometric quotient
(x^r + 1)/(x+1) is congruent to r modulo three. -/
private theorem odd_quotient (x r : ℕ) (hx : x%3=2) (hr : r%2=1) :
    ∃ c, x^r+1=(x+1)*c ∧ c%3=r%3 := by
  obtain ⟨k,rfl⟩ : ∃ k, r=2*k+1 := ⟨r/2,by omega⟩
  induction k with
  | zero => exact ⟨1,by simp,by decide⟩
  | succ k ih =>
    obtain ⟨c,hc,hm⟩ := ih (by omega)
    refine ⟨c+x^(2*k+1)*(x-1),?_,?_⟩
    · have hsub : x-1+1=x := by omega
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,mul_add,←hc]
      nlinarith [congrArg (fun v => x^(2*k+1)*x*v) hsub,
        congrArg (fun v => x^(2*k+1)*v) hsub]
    · rw [Nat.add_mod, Nat.mul_mod,odd_power_mod_three x k hx,hm]
      have hx' : (x-1)%3=1 := by omega
      rw [hx']
      omega

/-- The marked-3 bound for every tested quotient, and the induced exponent bound at index zero. -/
theorem multiplicity_budget :
    let counted (p : ℕ) : Bool := decide (p ≠ 2 ∧ p % 3 ≠ 1)
    let weight (n : ℕ) := (n.primeFactorsList.filter counted).length
    let tests (c x : ℕ) : Prop :=
      (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
        (∀ p, Nat.Prime p → 3 ≤ p → f p ≤ f (1+p)) → f x ≤ 2 * f c * x) ∧
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ p, Nat.Prime p → 3 ≤ p → g p ≤ (if p = r then 2 else 1) * g (1+p)) →
        g x ≤ 2 * g c)
    let quotient (k d : ℕ) : ℕ := (2 ^ (2^k*d) + 1) / (2^(2^k) + 1)
    (∀ {c x : ℕ}, 0 < c → 0 < x → tests c x → weight x ≤ 1 + weight c) ∧
    (∀ {c d : ℕ}, 0 < c → Odd d → tests c (quotient 0 d) → weight d ≤ 1 + weight c) := by
  intro counted weight tests quotient
  have weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
      weight (a * b) = weight a + weight b := by
    simpa [weight,List.filter_append] using
      ((Nat.perm_primeFactorsList_mul ha hb).filter counted).length_eq
  let marker : ℕ →* ℕ :=
    { toFun n := if n = 0 then 0 else 2 ^ weight n
      map_one' := by simp [weight]
      map_mul' a b := by
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        simp [ha,hb,weight_mul ha hb,pow_add] }
  have marker_value {n : ℕ} (hn : n ≠ 0) : marker n = 2 ^ weight n := if_neg hn

  have marker_pos {n : ℕ} (hn : 0 < n) : 0 < marker n := by
    rw [marker_value hn.ne']; positivity

  have marker_prime {p : ℕ} (hp : p.Prime) :
      marker p = if counted p then 2 else 1 := by
    rw [marker_value hp.ne_zero]
    simp [weight, Nat.primeFactorsList_prime hp]
    split <;> simp_all

  have marker_dvd {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : marker a ≤ marker b := by
    obtain ⟨u,rfl⟩ := h
    rw [map_mul]
    have hu : 0 < u := Nat.pos_of_mul_pos_left hb
    simpa using Nat.mul_le_mul_left (marker a) (marker_pos hu)

  have marker_step (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
      marker p ≤ (if p = 3 then 2 else 1) * marker (1+p) := by
    have pos := marker_pos (n := 1+p) (by omega)
    rw [marker_prime hp]
    by_cases eq : p = 3
    · subst p
      change 2 ≤ 2 * marker (1+3)
      omega
    by_cases ct : counted p
    · simp [eq,ct]
      have rc : p % 3 ≠ 1 := (of_decide_eq_true ct).2
      have nz : p % 3 ≠ 0 := fun h => eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have hdiv : 3 ∣ 1+p := by omega
      have g := marker_dvd hdiv (by omega)
      simpa [marker_prime Nat.prime_three,counted] using g
    · simp [ct,eq]
      omega

  have positive_weight {n : ℕ} (hn : Odd n) (hm : n % 3 ≠ 1) : 0 < weight n := by
    by_contra! no
    have empty : n.primeFactorsList.filter counted = [] := List.length_eq_zero_iff.mp (by simpa [weight] using no)
    have all : ∀ p ∈ n.primeFactorsList, p % 3 = 1 := by
      intro p hp
      have pne : p ≠ 2 := by
        rintro rfl
        have h := Nat.dvd_of_mem_primeFactorsList hp
        obtain ⟨t,ht⟩ := hn
        omega
      by_contra nh
      have mem : p ∈ n.primeFactorsList.filter counted := List.mem_filter.mpr ⟨hp, by simp [counted,pne,nh]⟩
      simp [empty] at mem
    have prod_residue (L : List ℕ) (hal : ∀ p ∈ L, p % 3 = 1) : L.prod % 3 = 1 := by
      induction L with
      | nil => decide
      | cons p L ih =>
        rw [List.prod_cons,Nat.mul_mod,hal p (by simp),ih (fun q h => hal q (by simp [h]))]
    exact hm (Nat.prod_primeFactorsList hn.pos.ne' ▸ prod_residue _ all)

  have list_charge (L : List ℕ) (ho : Odd L.prod) :
      1 + (L.filter counted).length ≤ weight (2 ^ L.prod + 1) := by
    induction L with
    | nil => norm_num [weight,Nat.primeFactorsList_prime Nat.prime_three,counted]
    | cons p L ih =>
      rw [List.prod_cons] at ho ⊢
      obtain ⟨hp,hL⟩ := Nat.odd_mul.mp ho
      have hp2 := Nat.odd_iff.mp hp
      have base : 2 ^ L.prod % 3 = 2 := by
        obtain ⟨k,hk⟩ := hL
        rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      obtain ⟨q,hq,qr⟩ := odd_quotient (2^L.prod) p base hp2
      have hodd : Odd q := by
        have hbase : Even ((2^L.prod)^p) :=
          ((by decide : Even (2 : ℕ)).pow_of_ne_zero hL.pos.ne').pow_of_ne_zero hp.pos.ne'
        apply (Nat.odd_mul.mp (_ : Odd ((2^L.prod+1)*q))).2
        rw [← hq]
        exact hbase.add_one
      rw [Nat.mul_comm p L.prod, pow_mul,hq,weight_mul (by positivity) hodd.pos.ne']
      by_cases ct : counted p
      · have inc := positive_weight hodd (qr ▸ (of_decide_eq_true ct).2)
        simp only [List.filter_cons_of_pos ct, List.length_cons]
        have smaller := ih hL
        omega
      · simp [ct]
        have := ih hL
        omega
  have mark_bound {c x : ℕ} (hc : 0 < c) (hx : 0 < x) (ht : tests c x) :
      weight x ≤ 1 + weight c := by
    have hb := ht.2 3 marker (by simp [marker_prime Nat.prime_two,counted])
      (fun _ => marker_pos) marker_step
    rw [marker_value hx.ne',marker_value hc.ne',← pow_succ'] at hb
    exact le_trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb) (by omega)

  have charge_exponent {c d : ℕ} (hc : 0 < c) (hd : Odd d) (test : tests c (quotient 0 d)) :
      weight d ≤ 1 + weight c := by
    obtain ⟨u,hu,_⟩ := odd_quotient 2 d (by decide) (Nat.odd_iff.mp hd)
    change 2 ^ d + 1 = 3 * u at hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have heq : quotient 0 d = u := by simp [quotient,hu]
    rw [heq] at test
    have charge := list_charge d.primeFactorsList (by rwa [Nat.prod_primeFactorsList hd.pos.ne'])
    rw [Nat.prod_primeFactorsList hd.pos.ne',hu,weight_mul (by decide) hu0] at charge
    have three : weight 3 = 1 := by norm_num [weight,Nat.primeFactorsList_prime Nat.prime_three,counted]
    change 1 + weight d ≤ weight 3 + weight u at charge
    rw [three] at charge
    exact (Nat.le_of_add_le_add_left charge).trans (mark_bound hc (Nat.pos_of_ne_zero hu0) test)
  exact ⟨fun hc hx ht => mark_bound hc hx ht, fun hc hd ht => charge_exponent hc hd ht⟩

/-- At positive dyadic index, bound the surviving quotients with the explicit factor budget. -/
def H1 : Prop :=
  let counted (p : ℕ) : Bool := decide (p ≠ 2 ∧ p % 3 ≠ 1)
  let weight (n : ℕ) := (n.primeFactorsList.filter counted).length
  let tests (c x : ℕ) : Prop :=
    (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
      (∀ p, Nat.Prime p → 3 ≤ p → f p ≤ f (1+p)) → f x ≤ 2 * f c * x) ∧
    (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
      (∀ p, Nat.Prime p → 3 ≤ p → g p ≤ (if p = r then 2 else 1) * g (1+p)) →
      g x ≤ 2 * g c)
  let quotient (k d : ℕ) : ℕ := (2 ^ (2^k*d) + 1) / (2^(2^k) + 1)
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ k : ℕ, 0 < k → {d : ℕ | Odd d ∧ tests c (quotient k d) ∧
      weight (quotient k d) ≤ 1 + weight c}.Finite

/-- At dyadic index zero, handle exponents with at least one prime congruent to 1 modulo 3. -/
def H2 : Prop :=
  let counted (p : ℕ) : Bool := decide (p ≠ 2 ∧ p % 3 ≠ 1)
  let weight (n : ℕ) := (n.primeFactorsList.filter counted).length
  let tests (c x : ℕ) : Prop :=
    (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
      (∀ p, Nat.Prime p → 3 ≤ p → f p ≤ f (1+p)) → f x ≤ 2 * f c * x) ∧
    (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
      (∀ p, Nat.Prime p → 3 ≤ p → g p ≤ (if p = r then 2 else 1) * g (1+p)) →
      g x ≤ 2 * g c)
  let quotient (k d : ℕ) : ℕ := (2 ^ (2^k*d) + 1) / (2^(2^k) + 1)
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {d : ℕ | Odd d ∧ tests c (quotient 0 d) ∧ weight d ≤ 1 + weight c ∧
      ∃ p ∈ d.primeFactors, p % 3 = 1}.Finite

/-- For exponents supported away from residue 1, only the size of the prime bases remains. -/
def H3 : Prop :=
  let counted (p : ℕ) : Bool := decide (p ≠ 2 ∧ p % 3 ≠ 1)
  let weight (n : ℕ) := (n.primeFactorsList.filter counted).length
  let tests (c x : ℕ) : Prop :=
    (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
      (∀ p, Nat.Prime p → 3 ≤ p → f p ≤ f (1+p)) → f x ≤ 2 * f c * x) ∧
    (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
      (∀ p, Nat.Prime p → 3 ≤ p → g p ≤ (if p = r then 2 else 1) * g (1+p)) →
      g x ≤ 2 * g c)
  let quotient (k d : ℕ) : ℕ := (2 ^ (2^k*d) + 1) / (2^(2^k) + 1)
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ d : ℕ, Odd d → tests c (quotient 0 d) →
      weight d ≤ 1 + weight c → (∀ p ∈ d.primeFactors, p % 3 ≠ 1) →
      ∀ p ∈ d.primeFactors, p ≤ B

theorem bounded_product (counted : ℕ → Bool) (L : List ℕ) (B : ℕ) (hb : ∀ p ∈ L, p ≤ B)
    (hc : ∀ p ∈ L, counted p) : L.prod ≤ B ^ (L.filter counted).length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hc p (by simp)
    simp only [List.prod_cons,List.filter_cons_of_pos hp,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (hb p (by simp)) (ih (fun q h => hb q (by simp [h])) (fun q h => hc q (by simp [h])))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4.H2 := by
  let counted (p : ℕ) : Bool := decide (p ≠ 2 ∧ p % 3 ≠ 1)
  let weight (n : ℕ) := (n.primeFactorsList.filter counted).length
  let tests (c x : ℕ) : Prop :=
    (∀ f : ℕ →* ℕ, f 2 = 2 → (∀ n, n ≤ f n) →
      (∀ p, Nat.Prime p → 3 ≤ p → f p ≤ f (1+p)) → f x ≤ 2 * f c * x) ∧
    (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
      (∀ p, Nat.Prime p → 3 ≤ p → g p ≤ (if p = r then 2 else 1) * g (1+p)) →
      g x ≤ 2 * g c)
  let quotient (k d : ℕ) : ℕ := (2 ^ (2^k*d) + 1) / (2^(2^k) + 1)
  have bounds := multiplicity_budget
  change (∀ {c x : ℕ}, 0 < c → 0 < x → tests c x → weight x ≤ 1 + weight c) ∧
    (∀ {c d : ℕ}, 0 < c → Odd d → tests c (quotient 0 d) → weight d ≤ 1 + weight c) at bounds
  intro hpos hres hsmooth c hodd hpower k
  change {d : ℕ | Odd d ∧ tests c (quotient k d)}.Finite
  by_cases hk : k = 0
  · subst k
    obtain ⟨B, hB⟩ := hsmooth c hodd hpower
    apply ((hres c hodd hpower).union (Set.finite_Iic ((B+1)^(1+weight c)))).subset
    rintro d ⟨hd,ht⟩
    have ch := bounds.2 hodd.pos hd ht
    by_cases hex : ∃ p ∈ d.primeFactors, p%3 = 1
    · exact Or.inl ⟨hd,ht,ch,hex⟩
    · push Not at hex
      apply Or.inr
      have bound := hB d hd ht ch hex
      have prod := bounded_product counted d.primeFactorsList (B+1) (fun p hp => by
        have := bound p (by simpa using hp)
        omega) (fun p hp => by
          have h2 : p ≠ 2 := by
            rintro rfl
            have h := Nat.dvd_of_mem_primeFactorsList hp
            obtain ⟨t,ht'⟩ := hd
            omega
          simp [counted,h2,hex p (by simpa using hp)])
      rw [Nat.prod_primeFactorsList hd.pos.ne'] at prod
      exact prod.trans (Nat.pow_le_pow_right (by omega) ch)
  · apply (hpos c hodd hpower k (by omega)).subset
    rintro d ⟨hd,ht⟩
    refine ⟨hd,ht,bounds.1 hodd.pos ?_ ht⟩
    apply Nat.div_pos _ (by positivity)
    apply Nat.add_le_add_right
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hd.pos)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1
