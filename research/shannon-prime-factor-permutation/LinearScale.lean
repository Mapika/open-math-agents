import Permutation

/-!
For the candidate-dependent Shannon sequence, the number of term indices i≤N
whose value is at most C*N is o(N) for each fixed C. The estimate uses periodic
counts of residues coprime to a fixed primorial and Euler’s finite product.
The sequence-specific input is the zero density of multiples of each prime.
-/
namespace ShannonGrowth
open Finset Filter
noncomputable section

def mult (a : ℕ → ℕ) (p n : ℕ) := ((range n).filter fun i => p ∣ a (i+1)).card

theorem modulus
    (euler : ∀ n : ℕ, (harmonic n : ℝ) ≤ ∏ p ∈ n.primesLE, (1-(p:ℝ)⁻¹)⁻¹)
    (D : ℕ) : ∃ M : ℕ, 0 < M ∧ D*M.totient ≤ M := by
  let x := Real.exp (D : ℝ)
  let n := ⌊x⌋₊
  let M := primorial n
  refine ⟨M,primorial_pos n,?_⟩
  have hh : (D:ℝ) ≤ (harmonic n : ℝ) := by
    simpa [n,x] using log_le_harmonic_floor x (Real.exp_pos _).le
  let P := ∏ p ∈ n.primesLE, (1-(p:ℝ)⁻¹)
  have hp : 0 < P := by
    apply Finset.prod_pos
    intro p h
    have ht : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  have hD : (D:ℝ)*P ≤ 1 := by
    have h := hh.trans (euler n)
    rw [Finset.prod_inv_distrib] at h
    exact (le_div_iff₀ hp).mp (by simpa [one_div,P] using h)
  have tot : (M.totient:ℝ) = (M:ℝ)*P := by
    have hr := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors M)
    push_cast at hr
    simpa [M,P,primeFactors_primorial] using hr
  have h := mul_le_mul_of_nonneg_left hD (show (0:ℝ)≤M by positivity)
  rw [mul_one] at h
  have out : (D:ℝ)*M.totient ≤ M := by rw [tot]; linarith
  exact_mod_cast out

theorem rare_non_coprime {a : ℕ → ℕ}
    (rare : ∀ p : ℕ, p.Prime → ∀ D : ℕ, ∃ N, ∀ n ≥ N, D*mult a p n ≤ n)
    {M : ℕ} (hM : 0<M) (K : ℕ) :
    ∃ N, ∀ n ≥ N, K*((range n).filter (fun i => ¬M.Coprime (a (i+1)))).card ≤ n := by
  let P := M.primeFactors
  let D := K*(P.card+1)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, D*mult a p n ≤ n := by
    rw [eventually_all_finset]
    intro p hp
    exact eventually_atTop.mpr (rare p (Nat.mem_primeFactors.mp hp).1 D)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  refine ⟨N,fun n hn => ?_⟩
  let S := (range n).filter fun i => ¬M.Coprime (a (i+1))
  have hc : S.card ≤ ∑ p ∈ P, mult a p n := by
    let I := fun p => (range n).filter (fun i => p ∣ a (i+1))
    apply le_trans (card_le_card (t:=P.biUnion I) ?_) card_biUnion_le
    intro i hi
    obtain ⟨hr,hbad⟩ := mem_filter.mp hi
    obtain ⟨p,hp,hpm,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpm,hM.ne'⟩,mem_filter.mpr ⟨hr,hpa⟩⟩
  have hs : D * (∑ p ∈ P, mult a p n) ≤ P.card*n := by
    rw [mul_sum]
    exact (sum_le_sum fun p h => hN n hn p h).trans_eq (by simp)
  have t := (Nat.mul_le_mul_left D hc).trans hs
  change K*S.card ≤ n
  apply Nat.le_of_mul_le_mul_left (c:=P.card+1) _ (by omega)
  calc
    (P.card+1)*(K*S.card) = D*S.card := by dsimp [D]; ring
    _ ≤ P.card*n := t
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem rectangle {a : ℕ → ℕ}
    (injective : Function.Injective (fun i => a (i+1)))
    (rare : ∀ p : ℕ, p.Prime → ∀ D : ℕ, ∃ N, ∀ n ≥ N, D*mult a p n ≤ n)
    (euler : ∀ n : ℕ, (harmonic n : ℝ) ≤ ∏ p ∈ n.primesLE, (1-(p:ℝ)⁻¹)⁻¹)
    (C K : ℕ) : ∃ N, ∀ n ≥ N, K*((range n).filter (fun i => a (i+1) ≤ C*n)).card ≤ n := by
  obtain ⟨M,hM,hphi⟩ := modulus euler (4*K*C)
  obtain ⟨N,hN⟩ := rare_non_coprime rare hM (2*K)
  refine ⟨max N (4*K*M.totient),fun n hn => ?_⟩
  let S := (range n).filter fun i => a (i+1) ≤ C*n
  let good := S.filter fun i => M.Coprime (a (i+1))
  let bad := S.filter fun i => ¬ M.Coprime (a (i+1))
  let A := (range M).filter (fun k => M.Coprime k)
  let Q := C*n/M+1
  have hc : good.card ≤ Q*M.totient := by
    let f := fun i => (a (i+1)/M,a (i+1)%M)
    have hmap : Set.MapsTo f good (↑((range Q) ×ˢ A : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro i hi
      obtain ⟨hs,hd⟩ := mem_filter.mp hi
      have hx := (mem_filter.mp hs).2
      change (a (i+1)/M,a (i+1)%M) ∈ ((range Q) ×ˢ A : Finset (ℕ × ℕ))
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx)),?_⟩
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ hM),?_⟩
      change M.gcd (a (i+1)%M) = 1
      rw [Nat.gcd_comm, ← Nat.gcd_rec]; exact hd
    have hpair := card_le_card_of_injOn f hmap (by
      intro i _ j _ h
      apply injective
      have hq := congrArg Prod.fst h
      have hr := congrArg Prod.snd h
      exact (Nat.mod_add_div (a (i+1)) M).symm.trans
        ((congrArg₂ (fun x y : ℕ => x + M*y) hr hq).trans (Nat.mod_add_div (a (j+1)) M)))
    simpa [A, Nat.totient_eq_card_coprime, card_product] using hpair
  have hsmall := Nat.mul_le_mul_left (4*K) hc
  have hbase : (C*n/M)*(4*K*M.totient) ≤ n := by
    apply Nat.le_of_mul_le_mul_left (c:=M) _ hM
    calc
      M*((C*n/M)*(4*K*M.totient)) = (C*n/M*M)*(4*K*M.totient) := by ring
      _ ≤ (C*n)*(4*K*M.totient) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = n*((4*K*C)*M.totient) := by ring
      _ ≤ n*M := Nat.mul_le_mul_left _ hphi
      _ = M*n := Nat.mul_comm ..
  have htail : 4*K*M.totient ≤ n := (le_max_right ..).trans hn
  have hgood : 2*K*good.card ≤ n := by
    dsimp [Q] at hsmall
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul] at hsmall
    nlinarith only [hsmall,hbase,htail]
  have hbad : 2*K*bad.card ≤ n := by
    apply le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hN n ((le_max_left ..).trans hn))
    exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have hsplit : good.card+bad.card=S.card := card_filter_add_card_filter_not ..
  change K*S.card ≤ n
  rw [← hsplit,Nat.mul_add]; nlinarith only [hgood,hbad]

end
end ShannonGrowth

namespace ShannonGrowth
open Finset
private theorem sparse_indices (p : ℕ) (hp : p.Prime) (K : ℕ) : ∃ N, ∀ n ≥ N, K*mult FactorWindow.a p n ≤ n := by
  apply ShannonEstimates.sparse_multiples
    (fun p s t hp hs ht hps hpt => Shannon.spacing hp hs ht hps hpt)
  apply ShannonEstimates.rare_of_counts ShannonUpper.H1
  apply ShannonEstimates.uniform_from_rough
  apply ShannonEstimates.finish_lower
  exact ShannonEstimates.lower_induction ShannonEstimates.rough_prime_base
    ShannonEstimates.quotient_logs ShannonSupply.supply
  exact hp
theorem below_linear_scale (C K : ℕ) : ∃ N, ∀ n ≥ N,
    K*((range n).filter (fun i => OMA.S_oeis_a356850.a (i+1) ≤ C*n)).card ≤ n := by
  have h := rectangle (a:=FactorWindow.a) (fun i j h => Nat.succ.inj (Shannon.injective h))
    sparse_indices ShannonSupply.harmonic_le_product C K
  simpa [FactorWindow.a, OMA.S_oeis_a356850.a, FactorWindow.terms] using h
end ShannonGrowth
#print axioms ShannonGrowth.below_linear_scale
