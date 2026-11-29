import Products
/-!
# Deadlines in Shannon's coprime walk (OEIS A354803 and A354804)
Ordowski and Sloane's observation for A088177/A088178 relates new primes to
visits to 1. Here counts of distinct edge labels give finite waiting times.
-/
namespace CoprimeWalk
open OMA.S_oeis_a354803 Finset

/-- The set of distinct entries in the x-by-x multiplication table. -/
def table (x : ℕ) : Finset ℕ :=
  ((Icc 1 x) ×ˢ (Icc 1 x)).image (fun ij => ij.1 * ij.2)

theorem mem_table {x u v : ℕ} (hu : u ∈ Icc 1 x) (hv : v ∈ Icc 1 x) :
    u*v ∈ table x :=
  mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩

theorem table_mono {x y : ℕ} (hle : x ≤ y) : table x ⊆ table y := by
  intro z hz
  obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hz
  obtain ⟨hu,hv⟩ := mem_product.mp h
  exact mem_table ((Icc_subset_Icc_right hle) hu) ((Icc_subset_Icc_right hle) hv)

theorem table_card_le_sq (x : ℕ) : (table x).card ≤ x^2 := by
  have h := card_image_le (s := (Icc 1 x) ×ˢ (Icc 1 x)) (f := fun ij => ij.1 * ij.2)
  simpa [table,card_product,Nat.card_Icc,pow_two] using h

/-- Within the given prefix, every prime has appeared both as a vertex
and as an edge label. Indices in this lemma start at zero. -/
theorem prime_table_deadline {p : ℕ} (hp : p.Prime) :
    (∃ k ≤ (table (p-1)).card+1, v k = p) ∧ (∃ i ≤ (table (p-1)).card+1, edge i = p) := by
  classical
  let hit := prime_hits p hp
  let k := Nat.find hit
  have hk : p ∣ v k := Nat.find_spec hit
  have before (i : ℕ) (hi : i < k) : ¬ p ∣ v i := Nat.find_min hit hi
  have pos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, v_zero] at hk
    exact hp.not_dvd_one hk
  have small (i : ℕ) (hi : i < k) : v i ≤ p-1 := by
    have le : v i ≤ p := by
      cases i with
      | zero => rw [v_zero]; exact hp.one_lt.le
      | succ j => exact next_le (prime_allowed hp (fun t ht => before t (by omega)))
    have ne : v i ≠ p := fun eq => before i hi (eq ▸ dvd_refl p)
    omega
  have bound : k ≤ (table (p-1)).card+1 := by
    by_contra! delay
    let B := (table (p-1)).card
    have sub : (range (B+1)).image edge ⊆ table (p-1) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have lt := mem_range.mp hj
      have hj' : j+1 < k := by dsimp [B] at lt; omega
      exact mem_table (mem_Icc.mpr ⟨vpos _,small (j+1) hj'⟩)
        (mem_Icc.mpr ⟨vpos _,small j (by omega)⟩)
    have h := card_le_card sub
    rw [card_image_of_injective _ edge_injective,card_range] at h
    exact (Nat.not_succ_le_self B) h
  obtain ⟨j,hj⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  have hv : v (j+1) = p := by
    apply Nat.le_antisymm (next_le (prime_allowed hp (fun i hi => before i (by omega))))
    rw [←hj]; exact Nat.le_of_dvd (vpos _) hk
  refine ⟨⟨j+1,by omega,hv⟩,?_⟩
  by_cases h1 : v j=1
  · exact ⟨j,by omega,by simp [edge,hv,h1]⟩
  have ha : allowed (j+1) 1 := by
    refine ⟨by decide,Nat.coprime_one_left _,?_⟩
    rw [one_mul,hv,prods_step,List.mem_cons]
    rintro (he|hm)
    · have e : p*1 = p*v j := by simpa [edge,hv] using he
      exact h1 (Nat.eq_of_mul_eq_mul_left hp.pos e).symm
    · obtain ⟨i,hi,he⟩ := mem_prods.mp hm
      have hd : p ∣ edge i := he.symm ▸ dvd_refl p
      rcases hp.dvd_mul.mp hd with ha|hb
      · exact before (i+1) (by omega) ha
      · exact before i (by omega) hb
  have h1' : v (j+1+1) = 1 := Nat.le_antisymm (next_le ha) (vpos _)
  exact ⟨j+1,by omega,by simp [edge,h1',hv]⟩
theorem prime_deadline {p : ℕ} (hp : p.Prime) :
    (∃ k ≤ (p-1)^2+1, v k = p) ∧ (∃ i ≤ (p-1)^2+1, edge i = p) := by
  obtain ⟨⟨k,hk,he⟩,⟨i,hi,hi'⟩⟩ := prime_table_deadline hp
  have bound := table_card_le_sq (p-1)
  exact ⟨⟨k,by omega,he⟩,⟨i,by omega,hi'⟩⟩
end CoprimeWalk

namespace CoprimeWalk
open OMA.S_oeis_a354803 Finset

/-- A supply of primes above m gives a simultaneous deadline for ALL products through m. -/
theorem uniform_table_deadline (m P : ℕ)
    (s : Finset ℕ) (many : m ≤ s.card)
    (primes : ∀ p ∈ s, p.Prime ∧ m < p ∧ p ≤ P) :
    ∀ t, 0 < t → t ≤ m → ∃ n, 1 ≤ n ∧ n ≤ (table (P-1)).card+3 ∧ a n * a (n+1) = t := by
  classical
  intro t ht htm
  suffices h : ∃ j ≤ (table (P-1)).card+2, edge j = t by
    obtain ⟨j,hj,he⟩ := h
    exact ⟨j+1,by omega,by omega,by simpa [edge,v_eq_a,mul_comm] using he⟩
  by_contra! absent
  let ix (p : ℕ) := if hp : p.Prime then (prime_table_deadline hp).2.choose else 0
  have hi {p} (hp : p.Prime) : ix p ≤ (table (p-1)).card+1 ∧ edge (ix p)=p := by
    simpa only [ix,dif_pos hp] using (prime_table_deadline hp).2.choose_spec
  have small {n : ℕ} (hn : n ≤ (table (P-1)).card+2) (hone : v n=1) : edge n < t := by
    have ha : allowed n t := by
      refine ⟨ht,hone ▸ Nat.coprime_one_right _,?_⟩
      rw [hone,mul_one]
      intro hm
      obtain ⟨i,hi',he⟩ := mem_prods.mp hm
      exact absent i (by omega) he
    have he : edge n ≤ t := by simpa [edge,hone] using next_le ha
    exact lt_of_le_of_ne he (absent n hn)
  have maps : ∀ p ∈ s, edge (ix p+1) ∈ Ioo 0 t := by
    intro p hps
    obtain ⟨hp,hmp,hpP⟩ := primes p hps
    obtain ⟨bound,he⟩ := hi hp
    have hpow : (table (p-1)).card ≤ (table (P-1)).card := card_le_card (table_mono (by omega))
    obtain h | h := ShannonProducts.coprime_prime_power_ends (k:=1) hp (spec (ix p)).2.1
      (by simpa [edge] using he)
    · exact mem_Ioo.mpr ⟨Nat.mul_pos (vpos _) (vpos _),small (by omega) h.1⟩
    · have b := small (by omega : ix p ≤ (table (P-1)).card+2) h.2
      omega
  have inj : Set.InjOn (fun p => edge (ix p+1)) (↑s : Set ℕ) := by
    intro p hp q hq he
    have eq : ix p=ix q := by have := edge_injective he; omega
    exact (hi (primes p hp).1).2.symm.trans ((congrArg edge eq).trans (hi (primes q hq).1).2)
  have h := card_le_card_of_injOn (fun p => edge (ix p+1)) maps inj
  rw [Nat.card_Ioo] at h
  omega

theorem uniform_product_deadline (m P : ℕ)
    (s : Finset ℕ) (many : m ≤ s.card)
    (primes : ∀ p ∈ s, p.Prime ∧ m < p ∧ p ≤ P) :
    ∀ t, 0 < t → t ≤ m → ∃ n, 1 ≤ n ∧ n ≤ (P-1)^2+3 ∧ a n * a (n+1) = t := by
  intro t ht htm
  obtain ⟨n,hn,hb,he⟩ := uniform_table_deadline m P s many primes t ht htm
  have b := table_card_le_sq (P-1)
  exact ⟨n,hn,by omega,he⟩

theorem source_prime_deadline {p : ℕ} (hp : p.Prime) :
    ∃ n, 1 ≤ n ∧ n ≤ (p-1)^2+2 ∧ a n=p := by
  obtain ⟨k,hk,he⟩ := (prime_deadline hp).1
  exact ⟨k+1,by omega,by omega,(v_eq_a k).symm.trans he⟩
#print axioms source_prime_deadline
#print axioms uniform_product_deadline
end CoprimeWalk

namespace CoprimeWalk
open OMA.S_oeis_a354803 Finset

/-- With primes numbered starting at 1, P is the (2m)-th prime. -/
theorem table_deadline_nth_prime (m : ℕ) :
    ∀ t, 0 < t → t ≤ m →
      ∃ n, 1 ≤ n ∧ n ≤ (table (Nat.nth Nat.Prime (2*m-1)-1)).card+3 ∧ a n * a (n+1)=t := by
  classical
  let f (i : ℕ) := Nat.nth Nat.Prime (m+i)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have inj : Function.Injective f := by
    intro i j he
    have eq := mono.injective he
    omega
  apply uniform_table_deadline m _ ((range m).image f)
  · simp [card_image_of_injective _ inj]
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have h := mem_range.mp hi
    exact ⟨Nat.prime_nth_prime _,by have := Nat.add_two_le_nth_prime (m+i); dsimp [f]; omega,
      mono.monotone (by omega)⟩
#print axioms table_deadline_nth_prime
theorem product_deadline_nth_prime (m : ℕ) :
    ∀ t, 0 < t → t ≤ m →
      ∃ n, 1 ≤ n ∧ n ≤ (Nat.nth Nat.Prime (2*m-1)-1)^2+3 ∧ a n * a (n+1)=t := by
  intro t ht htm
  obtain ⟨n,hn,hb,he⟩ := table_deadline_nth_prime m t ht htm
  have b := table_card_le_sq (Nat.nth Nat.Prime (2*m-1)-1)
  exact ⟨n,hn,by omega,he⟩
#print axioms product_deadline_nth_prime
end CoprimeWalk
