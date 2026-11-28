import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3

/-!
# Density zero of the small-prime obstructions in Erdős 396

The target is the second hypothesis of Rexarrior's reduction PR 42437.
Kummer's carry criterion controls the numerator. A low residue bounds the
denominator outside a small exceptional set. Disjoint higher blocks supply
all required carries whenever one block consists solely of digits p−1.
Pomerance, Divisors of the Middle Binomial Coefficient (2015), Lemma 2,
gives a stronger lower-tail estimate for the numerator. Together with
counting the endpoints in L residue classes modulo a prime power, it already
implies this fixed-prime density conclusion. Ford and Konyagin, Divisibility
of the Central Binomial Coefficient, Section 2, give related estimates.
Here we prove the child directly using finite counting and Kummer's formula.
-/

open scoped Classical
namespace OMA.Density396
open Finset

lemma block_carries {p b u n : ℕ} (hp : p.Prime)
    (hd : p^b ∣ n/p^u+1) : b ≤ n.centralBinom.factorization p := by
  let B := max (u+b) (Nat.log p (n+n))+1
  have hB : Nat.log p (n+n)<B := by dsimp [B]; omega
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hB]
  calc
    b = (Ico 1 (b+1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun i => u+i) _ (by intro x _ y _ e; exact Nat.add_left_cancel e)
      intro i hi
      obtain ⟨hi0,hib⟩ := mem_Ico.mp hi
      have hh := (pow_dvd_pow p (show i≤b by omega)).trans hd
      have hi2 : 1 < p^i := one_lt_pow₀ hp.one_lt (by omega)
      have he := Nat.mod_eq_zero_of_dvd hh
      rw [Nat.add_mod, Nat.mod_eq_of_lt hi2] at he
      have red := Nat.mod_lt (n/p^u) (by omega : 0<p^i)
      have last : (n/p^u)%p^i+1=p^i := by
        by_contra! hn
        rw [Nat.mod_eq_of_lt (show (n/p^u)%p^i+1 < p^i by omega)] at he
        exact Nat.succ_ne_zero _ he
      have low := Nat.div_mul_le_self (n % (p^u*p^i)) (p^u)
      rw [Nat.mod_mul_right_div_self] at low
      have hc := Nat.mul_le_mul_right (p^u) (show p^i ≤ 2*((n/p^u)%p^i) by omega)
      change u+i ∈ _
      apply mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [B]; omega⟩,?_⟩
      rw [pow_add]
      nlinarith

lemma factor_lt_of_mod {p n b : ℕ} (hp : p.Prime) (hr : n%p^b≠0) :
    n.factorization p < b := by
  have hn : n ≠ 0 := by rintro rfl; simp at hr
  by_contra! h
  exact hr (Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hn).mpr h))

lemma window_bound {p n b L : ℕ} (hp : p.Prime) (hr : L≤n%p^b) :
    (n.descFactorial L).factorization p ≤ b*L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hn := Nat.mod_le n (p^b)
    have hdiff : (n-L)%p^b ≠ 0 := by
      intro hz
      have he : n ≡ L [MOD p^b] :=
        ((Nat.modEq_iff_dvd' (by omega : L≤n)).mpr (Nat.dvd_of_mod_eq_zero hz)).symm
      have hh : n%p^b = L%p^b := he
      have hbig := Nat.mod_le L (p^b)
      omega
    have hlt := factor_lt_of_mod hp hdiff
    rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.add_apply,Nat.mul_succ]
    have := ih (by omega)
    omega

lemma radix_injective {Q : ℕ} : Function.Injective (fun n : ℕ => (n/Q,n%Q)) := by
  intro x y h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  dsimp at ha hb
  simpa only [ha,hb,Nat.div_add_mod] using (Nat.div_add_mod x Q).symm.trans (by rw [ha,hb,Nat.div_add_mod])

lemma low_count (N Q L : ℕ) :
    ((range N).filter fun n => n%Q<L).card ≤ (N/Q+1)*L := by
  have h := Finset.card_le_card_of_injOn (s:=(range N).filter fun n => n%Q<L)
    (t:=range (N/Q+1) ×ˢ range L) (fun n => (n/Q,n%Q)) (by
      intro n hn
      obtain ⟨hn,hr⟩ := mem_filter.mp hn
      have hle := Nat.div_le_div_right (mem_range.mp hn).le (c:=Q)
      change (n/Q,n%Q) ∈ range (N/Q+1) ×ˢ range L
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr hr⟩) (radix_injective.injOn)
  simpa using h

lemma avoid_full {Q : ℕ} (hQ : 1<Q) (s T : ℕ) :
    ((range (T*Q^s)).filter fun n => ∀ i<s, n/Q^i%Q ≠ Q-1).card ≤ T*(Q-1)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    let U := (range (T*Q^(s+1))).filter fun n => ∀ i<s+1, n/Q^i%Q ≠ Q-1
    let W := (range (T*Q^s)).filter fun m => ∀ i<s, m/Q^i%Q ≠ Q-1
    have maps : Set.MapsTo (fun n : ℕ => (n/Q,n%Q)) (U : Set ℕ)
        ((W ×ˢ range (Q-1) : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)) := by
      intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      have low := hd 0 (by omega)
      simp at low
      have red := Nat.mod_lt n (by omega : 0<Q)
      change (n/Q,n%Q) ∈ W ×ˢ range (Q-1)
      apply mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩, mem_range.mpr (by omega)⟩
      · apply (Nat.div_lt_iff_lt_mul (by omega : 0<Q)).mpr
        simpa only [pow_succ,mul_assoc] using mem_range.mp hn
      · intro i hi
        have h := hd (i+1) (by omega)
        simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h
    have hc := Finset.card_le_card_of_injOn _ maps (radix_injective.injOn)
    rw [card_product,card_range] at hc
    exact hc.trans (by simpa only [pow_succ,mul_assoc] using Nat.mul_le_mul_right (Q-1) ih)

lemma avoid_count {Q : ℕ} (hQ : 1<Q) (s N : ℕ) :
    ((range N).filter fun n => ∀ i<s, n/Q^i%Q ≠ Q-1).card ≤
    (N/Q^s+1)*(Q-1)^s := by
  have hN := Nat.lt_mul_div_succ N (pow_pos (by omega : 0<Q) s)
  have h := Finset.filter_subset_filter (fun n => ∀ i<s, n/Q^i%Q ≠ Q-1)
    (Finset.range_mono (show N ≤ (N/Q^s+1)*Q^s by simpa [mul_comm] using hN.le))
  exact (card_le_card h).trans (avoid_full hQ s _)


lemma squeeze_pow (x s : ℕ) : (x+s)*x^s ≤ x*(x+1)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp only [pow_succ]
    nlinarith [Nat.mul_le_mul_right (x+1) ih, Nat.zero_le (s*x^s)]

lemma ratio_precision (q d : ℕ) (hq : 1<q) :
    ∃ s : ℕ, d*(q-1)^s ≤ q^s := by
  let x := q-1
  have hp : 0<x := by dsimp [x]; omega
  let s := d*x
  refine ⟨s,?_⟩
  have ha := squeeze_pow x s
  have eq : x+1=q := by dsimp [x]; omega
  rw [eq] at ha
  apply Nat.le_of_mul_le_mul_left (c:=x) _ hp
  change x*(d*x^s) ≤ x*q^s
  calc
    _ = s*x^s := by dsimp [s]; ring
    _ ≤ (x+s)*x^s := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := ha

lemma endpoint_sparse (L p d : ℕ) (hp : p.Prime) (_hd : 0<d) : ∃ M : ℕ, ∀ N≥M,
    d*((range N).filter fun n => n.centralBinom.factorization p < (n.descFactorial L).factorization p).card < N := by
  let b := 8*d*L+1
  let A := p^b
  let e := b*L+1
  let Q := p^e
  have hA : 8*d*L < A := by have h := Nat.lt_pow_self (n:=b) hp.one_lt; dsimp [b,A] at *; omega
  have hQ : 1<Q := one_lt_pow₀ hp.one_lt (by dsimp [e]; omega)
  obtain ⟨s,hs⟩ := ratio_precision Q (8*d) hQ
  refine ⟨max A (Q^s)+1, ?_⟩
  intro N hN
  let Bad := (range N).filter fun n => n.centralBinom.factorization p < (n.descFactorial L).factorization p
  let Low := (range N).filter fun n => n%A<L
  let NoBlock := (range N).filter fun n => ∀ i<s, n/Q^i%Q ≠ Q-1
  have inc : Bad ⊆ Low ∪ NoBlock := by
    intro n hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    by_cases hlow : n%A<L
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hlow⟩)
    apply mem_union_right _ (mem_filter.mpr ⟨hn,?_⟩)
    intro i hi hfull
    have hdiv : Q ∣ n/Q^i+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hfull, Nat.mod_eq_of_lt hQ, Nat.sub_add_cancel (by omega : 1≤Q), Nat.mod_self]
    have hh : p^e ∣ n/p^(e*i)+1 := by simpa only [Q,←pow_mul] using hdiv
    have hc := block_carries hp hh
    have hw := window_bound (b:=b) hp (le_of_not_gt hlow)
    dsimp [e] at hc
    omega
  have cnt := (card_le_card inc).trans (card_union_le ..)
  have na : 8*d*Low.card ≤ 2*N := by
    calc
      _ ≤ 8*d*((N/A+1)*L) := Nat.mul_le_mul_left _ (low_count ..)
      _ = (N/A+1)*(8*d*L) := by ring
      _ ≤ (N/A+1)*A := Nat.mul_le_mul_left _ hA.le
      _ ≤ _ := by rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self N A; omega
  have nb : 8*d*NoBlock.card ≤ 2*N := by
    calc
      _ ≤ 8*d*((N/Q^s+1)*(Q-1)^s) := Nat.mul_le_mul_left _ (avoid_count hQ s N)
      _ = (N/Q^s+1)*(8*d*(Q-1)^s) := by ring
      _ ≤ (N/Q^s+1)*Q^s := Nat.mul_le_mul_left _ hs
      _ ≤ _ := by rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self N (Q^s); omega
  change d*Bad.card < N
  have mc := Nat.mul_le_mul_left (8*d) cnt
  rw [Nat.mul_add] at mc
  have hN0 : 0<N := by omega
  nlinarith only [na,nb,mc,hN0]

lemma start_sparse (L p d : ℕ) (hp : p.Prime) (hd : 0 < d) : ∃ M : ℕ, ∀ N≥M,
    d*((range N).filter fun a => (a+L).centralBinom.factorization p <
      ((a+L).descFactorial L).factorization p).card < N := by
  obtain ⟨M,hM⟩ := endpoint_sparse L p (2*d) hp (by omega)
  refine ⟨max M L,?_⟩
  intro N hN
  have h := hM (N+L) (by omega)
  have hc := Finset.card_le_card_of_injOn
    (s:=(range N).filter fun a => (a+L).centralBinom.factorization p < ((a+L).descFactorial L).factorization p)
    (t:=(range (N+L)).filter fun n => n.centralBinom.factorization p < (n.descFactorial L).factorization p)
    (fun a => a+L) (by
      intro a ha
      obtain ⟨ha,hbad⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (mem_range.mp ha) _),hbad⟩)
    (by intro a _ b _ hab; exact Nat.add_right_cancel hab)
  have hh := (Nat.mul_le_mul_left (2*d) hc).trans_lt h
  have hle : L ≤ N := by omega
  rw [Nat.mul_assoc] at hh
  omega

lemma set_sparse (L : ℕ) (P : Finset ℕ) : ∀ d : ℕ, 0<d → ∃ M : ℕ, ∀ N≥M,
    d*((range N).filter fun a => ∃ p ∈ P, p.Prime ∧ (a+L).centralBinom.factorization p <
        ((a+L).descFactorial L).factorization p).card < N := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro d hd
    exact ⟨1, fun N hN => by simpa using (show 0<N by omega)⟩
  | @insert p P hP ih =>
    intro d hd
    obtain ⟨K,hK⟩ := ih (2*d) (by omega)
    by_cases hp : p.Prime
    · obtain ⟨J,hJ⟩ := start_sparse L p (2*d) hp (by omega)
      refine ⟨max K J,?_⟩
      intro N hN
      let E := (range N).filter fun a => ∃ q ∈ P, q.Prime ∧ (a+L).centralBinom.factorization q <
        ((a+L).descFactorial L).factorization q
      let F := (range N).filter fun a => (a+L).centralBinom.factorization p <
        ((a+L).descFactorial L).factorization p
      have hE : 2*d*E.card<N := hK N (by omega)
      have hF : 2*d*F.card<N := hJ N (by omega)
      have sub : ((range N).filter fun a => ∃ q ∈ insert p P, q.Prime ∧ (a+L).centralBinom.factorization q <
        ((a+L).descFactorial L).factorization q) ⊆ E∪F := by
        intro a ha
        obtain ⟨haa,q,hq,hprime,hbad⟩ := mem_filter.mp ha
        rcases mem_insert.mp hq with eq | hq
        · subst q
          exact mem_union_right _ (mem_filter.mpr ⟨haa,hbad⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨haa,q,hq,hprime,hbad⟩)
      have bound := Nat.mul_le_mul_left d ((card_le_card sub).trans (card_union_le ..))
      rw [Nat.mul_add] at bound
      rw [Nat.mul_assoc] at hE hF
      omega
    · refine ⟨K,?_⟩
      intro N hN
      have sub : ((range N).filter fun a => ∃ q ∈ insert p P, q.Prime ∧ (a+L).centralBinom.factorization q <
        ((a+L).descFactorial L).factorization q) ⊆ (range N).filter fun a => ∃ q ∈ P, q.Prime ∧
          (a+L).centralBinom.factorization q < ((a+L).descFactorial L).factorization q := by
        intro a ha
        obtain ⟨haa,q,hq,hprime,hbad⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨haa,q,(mem_insert.mp hq).resolve_left (by rintro rfl; exact hp hprime),hprime,hbad⟩
      have he := hK N hN
      have bound := Nat.mul_le_mul_left d (card_le_card sub)
      rw [Nat.mul_assoc] at he
      omega

end OMA.Density396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3.H2 := by
  intro L d hd
  obtain ⟨M,hM⟩ := OMA.Density396.set_sparse L (Finset.range (L+1)) d hd
  refine ⟨M,?_⟩
  intro N hN
  refine lt_of_eq_of_lt ?_ (hM N hN)
  apply congrArg (fun S : Finset ℕ => d*S.card)
  apply Finset.filter_congr_decidable
