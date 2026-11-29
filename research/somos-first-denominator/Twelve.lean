import OMAStatements.S_oeis_a030127
import OMAStatements.S_oeis_a101591

/-!
STATUS: PARTIAL. Every order divisible by twelve has its first nonintegral term
at 2k. Both source conventions are used: the abstract rational recurrence of
A030127 and the recursively defined function of A101591. Hernandez Juan's
first integer block (section 2.1) is the benchmark. The proof below works
directly with the registered recurrence, shifting one finite product sum and
comparing its two boundary terms modulo three.
-/
namespace SomosTwelve
open Finset

private theorem sum_slide {R : Type} [AddCommMonoid R] {m : ℕ} (hm : 0 < m)
    (f g : ℕ → R) (h : ∀ j, j+1 < m → f (j+1)=g j) :
    ∑ j ∈ range m, f j + g (m-1) = ∑ j ∈ range m, g j + f 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [sum_range_succ' f, sum_range_succ g]
    have e : ∑ j ∈ range m, f (j+1) = ∑ j ∈ range m, g j :=
      sum_congr rfl (fun j hj => h j (by simpa using hj))
    rw [e]; simp; ac_rfl

private theorem as_range {R : Type} [AddCommMonoid R] (f : ℕ → R) (m) :
    ∑ i ∈ Icc 1 m, f i = ∑ j ∈ range m, f (j+1) := by
  rw [show Icc 1 m = Ico 1 (m+1) by ext j;simp, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

def numerator {R : Type} [Semiring R] (F : ℕ → R) (k m t : ℕ) :=
  ∑ j ∈ range m, F (t-(j+1)) * F (t-k+(j+1))

theorem mod_three (m : ℕ) (hm : 4 ≤ m) (six : 6 ∣ m) (F : ℕ → ZMod 3)
    (init : ∀ i, i < 2*m → F i=1)
    (rec : ∀ t, 2*m ≤ t → t < 4*m → F t = numerator F (2*m) m t) :
    numerator F (2*m) m (4*m) = 2 := by
  have m0 : (m : ZMod 3)=0 := (ZMod.natCast_eq_zero_iff m 3).mpr
    (dvd_trans (by decide : 3 ∣ 6) six)
  have b0 : F (2*m)=0 := by
    rw [rec _ le_rfl (by omega),numerator]
    calc
      _ = ∑ _j ∈ range m, (1 : ZMod 3) := sum_congr rfl (by
        intro j hj;have jlt := mem_range.mp hj;rw [init _ (by omega),init _ (by omega),one_mul])
      _ = 0 := by simp [m0]
  have simple (t) (ht : t ≤ m) :
      F (2*m+t)= ∑ j ∈ range m, F ((2*m+t)-(j+1)) := by
    rw [rec _ (by omega) (by omega),numerator]
    apply sum_congr rfl
    intro j hj;have jlt:=mem_range.mp hj
    by_cases h : 2*m+t-2*m+(j+1) < 2*m
    · rw [init _ h,mul_one]
    · have e : 2*m+t-(j+1)=2*m := by omega
      rw [e,b0,zero_mul]
  have step (t) (ht : t < m) : F (2*m+(t+1)) = 2*F (2*m+t)-1 := by
    have h := sum_slide (R:=ZMod 3) (by omega : 0 < m)
      (fun j => F (2*m+(t+1)-(j+1))) (fun j => F (2*m+t-(j+1))) (by
        intro j _;congr 1;omega)
    rw [←simple (t+1) (by omega),←simple t (by omega)] at h
    rw [init (2*m+t-(m-1+1)) (by omega), show 2*m+(t+1)-(0+1)=2*m+t by omega] at h
    linear_combination h
  have twice (t) (ht : t+2 ≤ m) : F (2*m+(t+2)) = F (2*m+t) := by
    rw [step (t+1) (by omega),step t (by omega)]
    have h : (3:ZMod 3)=0 := by decide
    linear_combination (F (2*m+t)-1)*h
  have b1 : F (2*m+1) = -1 := by simpa [b0] using step 0 (by omega)
  have od (s) (hs : 2*s+1 ≤ m) : F (2*m+(2*s+1)) = -1 := by
    induction s with
    | zero => simpa using b1
    | succ s ih =>
      have eq := twice (2*s+1) (by omega)
      rw [ih (by omega)] at eq
      convert eq using 2; omega
  have last : F (2*m+(m-1)) = -1 := by
    obtain ⟨u,eu⟩ := six
    have a := od (3*u-1) (by omega)
    convert a using 2; omega
  let f (j : ℕ) := F (4*m-(j+1))*F (4*m-2*m+(j+1))
  let g (j : ℕ) := F (4*m-1-(j+1))*F (4*m-1-2*m+(j+1))
  have sh := sum_slide (R:=ZMod 3) (by omega : 0 < m) f g (by
    intro j hj;unfold f g
    rw [show 4*m-(j+1+1)=4*m-1-(j+1) by omega]
    rw [show 4*m-2*m+(j+1+1)=2*m+(j+2) by omega,twice j (by omega)]
    congr 2; omega)
  have prior : ∑ j ∈ range m, g j = F (4*m-1) := (rec _ (by omega) (by omega)).symm
  rw [prior] at sh
  have gl : g (m-1)=1 := by
    unfold g
    rw [show 4*m-1-(m-1+1)=2*m+(m-1) by omega,
      show 4*m-1-2*m+(m-1+1)=2*m+(m-1) by omega,last];ring
  have fl : f 0=F (4*m-1)*(-1) := by
    unfold f
    rw [show 4*m-2*m+(0+1)=2*m+1 by omega,b1]
  rw [gl,fl] at sh
  change ∑ j ∈ range m, f j = 2
  have h3 : (3:ZMod 3)=0 := by decide
  linear_combination sh - h3

theorem integral_prefix {k : ℕ} (hk : 8 ≤ k) (S : ℕ → ℚ)
    (init : ∀ i, i < k → S i = 1)
    (rec : ∀ t, k ≤ t → S t = numerator S k (k/2) t / S (t-k)) :
    ∀ i < 2*k, ∃ z : ℤ, (z:ℚ) = S i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : i < k
    · exact ⟨1,by simp [init i h]⟩
    rw [rec i (by omega), init (i-k) (by omega), div_one]
    let R := (Int.castRingHom ℚ).range
    change numerator S k (k/2) i ∈ R
    apply R.sum_mem
    intro j hj
    have hj' := mem_range.mp hj
    apply R.mul_mem
    · exact ih _ (by omega) (by omega)
    · exact ih _ (by omega) (by omega)

theorem first_multiple_twelve (k : ℕ) (hk : 8 ≤ k) (h12 : 12 ∣ k) (S : ℕ → ℚ)
    (init : ∀ i, i < k → S i = 1)
    (hrec : ∀ t, k ≤ t → S t =
      (∑ j ∈ Icc 1 (k/2), S (t-j)*S (t-k+j)) / S (t-k)) :
    (∀ i < 2*k, ∃ z : ℤ, S i=z) ∧ ¬ ∃ z : ℤ, S (2*k)=z := by
  have moves (t) (ht : k ≤ t) : S t=numerator S k (k/2) t / S (t-k) := by
    simpa only [numerator,as_range] using hrec t ht
  have ip := integral_prefix hk S init moves
  let I (i : ℕ) := (S i).num
  let F (i : ℕ) := (I i : ZMod 3)
  have cast_I (i) (hi : i < 2*k) : (I i : ℚ) = S i := by
    obtain ⟨z,h⟩ := ip i hi
    simp [I,←h]
  have FI (t) (ht : t ≤ 2*k) : ((numerator I k (k/2) t : ℤ) : ℚ) = numerator S k (k/2) t := by
    unfold numerator
    push_cast
    apply sum_congr rfl
    intro j hj
    have lt:=mem_range.mp hj
    rw [cast_I (t-(j+1)) (by omega),cast_I (t-k+(j+1)) (by omega)]
  have FI' (t) : ((numerator I k (k/2) t : ℤ) : ZMod 3) = numerator F k (k/2) t := by
    unfold numerator F;push_cast;rfl
  obtain ⟨u,hu⟩ := h12
  let m := 6*u
  have six : 6∣m := ⟨u,rfl⟩
  have km : k=2*m := by dsimp [m];omega
  have half : k/2=m := by omega
  have fm (i) (hi : i < k) : F i=1 := by simp [F,I,init i hi]
  have fr (t) (hlo : k ≤ t) (hhi : t < 2*k) : F t=numerator F k (k/2) t := by
    have hh := moves t hlo
    rw [init (t-k) (by omega),div_one,←FI t (by omega),←cast_I t hhi] at hh
    have e : I t = numerator I k (k/2) t := by exact_mod_cast hh
    change (I t : ZMod 3) = _
    rw [e,FI']
  have val : numerator F k (k/2) (2*k) = 2 := by
    rw [half,km,show 2*(2*m)=4*m by omega]
    apply mod_three _ (by omega) six
    · simpa only [km] using fm
    · simpa only [km,show 2*m/2=m by omega,show 2*(2*m)=4*m by omega] using fr
  refine ⟨fun i hi => (ip i hi).imp fun _ h => h.symm,?_⟩
  rintro ⟨z,hz⟩
  have base : S k = (k/2 : ℕ) := by
    rw [moves k le_rfl,numerator,init (k-k) (by omega),div_one]
    calc
      _ = ∑ _j ∈ range (k/2), (1 : ℚ) := sum_congr rfl (by
        intro j hj;have lt := mem_range.mp hj
        rw [init _ (by omega),init _ (by omega),one_mul])
      _ = _ := by simp
  have hq := moves (2*k) (by omega)
  rw [show 2*k-k=k by omega,base,hz,←FI _ le_rfl] at hq
  have ne : (k/2 : ℕ) ≠ 0 := by omega
  have e : z * ((k/2 : ℕ):ℤ) = numerator I k (k/2) (2*k) := by
    apply (Int.cast_inj (α:=ℚ)).mp
    rw [Int.cast_mul, Int.cast_natCast]
    exact (eq_div_iff (by exact_mod_cast ne : ((k/2 : ℕ):ℚ) ≠ 0)).mp hq
  have er := congrArg (Int.castRingHom (ZMod 3)) e
  have h3 : ((k/2 : ℕ):ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by
    rw [half];exact dvd_trans (by decide : 3∣6) six)
  change ((z*((k/2:ℕ):ℤ):ℤ):ZMod 3) = _ at er
  simp only [Int.cast_mul,Int.cast_natCast] at er
  rw [h3,mul_zero] at er
  have h0 : (0:ZMod 3)=numerator F k (k/2) (2*k) := er.trans (FI' _)
  rw [val] at h0
  exact (by decide : (0:ZMod 3) ≠ 2) h0

/-- In the normalization of A101591, every order divisible by twelve first fails at 2k. -/
theorem source_twelve (k : ℕ) (hk : 8 ≤ k) (h12 : 12 ∣ k) :
    (∀ i < 2*k, (OMA.S_oeis_a101591.somos k i).den = 1) ∧
    (OMA.S_oeis_a101591.somos k (2*k)).den ≠ 1 := by
  let S := OMA.S_oeis_a101591.somos k
  obtain ⟨before,fails⟩ := first_multiple_twelve k hk h12 S
    (by intro i hi; dsimp [S]; rw [OMA.S_oeis_a101591.somos.eq_1, dif_pos (Or.inl hi)])
    (by
      intro t ht; dsimp [S]; rw [OMA.S_oeis_a101591.somos.eq_1, dif_neg (by omega)]
      congr 1
      exact Finset.sum_attach (Icc 1 (k/2)) (fun j => S (t-j)*S (t-k+j)))
  constructor
  · intro i hi
    obtain ⟨z,eq⟩ := before i hi
    change (S i).den=1
    rw [eq];simp
  · exact fun h => fails ⟨_, ((Rat.den_eq_one_iff _).mp h).symm⟩

#print axioms first_multiple_twelve
#print axioms source_twelve
end SomosTwelve
