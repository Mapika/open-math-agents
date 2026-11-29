import Products
namespace CoprimeWalk
open OMA.S_oeis_a354803

theorem pow_divides_coprime_product {p k x y : ℕ} (hp : p.Prime) (hxy : x.Coprime y)
    (hd : p^k ∣ x*y) : p^k ∣ x ∨ p^k ∣ y := by
  by_cases hx : p ∣ x
  · have hy : ¬p ∣ y := fun hy => hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hx hy)
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hy).pow_left k).dvd_of_dvd_mul_right hd)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hx).pow_left k).dvd_of_dvd_mul_left hd)

theorem first_multiple_eq_power {p k n : ℕ} (hp : p.Prime) (hd : p^k ∣ v n)
    (hbefore : ∀ j<n, ¬p^k ∣ v j) : v n=p^k := by
  cases n with
  | zero =>
    exact Nat.le_antisymm (by rw [v_zero]; exact pow_pos hp.pos _) (Nat.le_of_dvd (vpos _) hd)
  | succ n =>
    apply Nat.le_antisymm _ (Nat.le_of_dvd (vpos _) hd)
    apply next_le
    refine ⟨pow_pos hp.pos _,Nat.Coprime.coprime_dvd_left hd (spec n).2.1,?_⟩
    intro hm
    obtain ⟨j,hj,he⟩ := mem_prods.mp hm
    have hdiv : p^k ∣ edge j := he.symm ▸ dvd_mul_right _ _
    rcases pow_divides_coprime_product hp (spec j).2.1 hdiv with h | h
    · exact hbefore (j+1) (by omega) h
    · exact hbefore j (by omega) h

theorem least_multiple_is_power (p k : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, 0 < n ∧ a n = p^k ∧ ∀ i, 0 < i → i < n → ¬p^k ∣ a i := by
  obtain ⟨j,hj,he⟩ := prime_power_terms p k hp
  have hit : ∃ t, p^k ∣ v t := by
    refine ⟨j-1,?_⟩
    rw [v_eq_a,show j-1+1=j by omega,he]
  let t := Nat.find hit
  have hb : ∀ i<t, ¬p^k ∣ v i := fun _ hi => Nat.find_min hit hi
  refine ⟨t+1,by omega,(v_eq_a t).symm.trans (first_multiple_eq_power hp (Nat.find_spec hit) hb),?_⟩
  intro i hi hlt
  have h := hb (i-1) (by omega)
  rwa [v_eq_a,show i-1+1=i by omega] at h
end CoprimeWalk
#print axioms CoprimeWalk.least_multiple_is_power
