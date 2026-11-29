import OMAStatements.S_oeis_a172572

/-! The coefficient and permutation framework adapts @0thomas's A172671
formalization (#113031). The binary polynomial omits all loops. Its derivative
subtracts the marked coordinate, which changes both the pointing equations
and the elimination. -/
namespace BalaMargins
open MvPolynomial

abbrev Col := Fin 6
abbrev Row := Finset Col
abbrev P := MvPolynomial Col ℚ

noncomputable def q : P :=
  X 0 * (X 1 + X 2 + X 3 + X 4 + X 5) +
  X 1 * (X 2 + X 3 + X 4 + X 5) +
  X 2 * (X 3 + X 4 + X 5) +
  X 3 * (X 4 + X 5) +
  X 4 * (X 5)

noncomputable def idx (b : ℕ) (u : Col → ℕ) : Col →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => b + u j)

lemma idx_apply (b : ℕ) (u : Col → ℕ) (i : Col) : idx b u i = b + u i := rfl

noncomputable def count (r b : ℕ) (u : Col → ℕ) : ℚ :=
  coeff (idx b u) (q ^ r)

lemma rename_q (i j : Col) : rename (Equiv.swap i j) q = q := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [q, Equiv.swap_apply_def, Fin.ext_iff] <;> ring

lemma deriv_q (i : Col) : pderiv i q = (∑ k : Col, X k) - X i := by
  fin_cases i <;>
    simp (disch := decide) [q, Fin.sum_univ_succ, pderiv_mul, Pi.single_apply, Fin.ext_iff] <;> ring

lemma perm_count (r b : ℕ) (u v : Col → ℕ) (i j : Col)
    (h : ∀ k, v k = u ((Equiv.swap i j) k)) : count r b u = count r b v := by
  have hm : (idx b u).mapDomain (Equiv.swap i j) = idx b v := by
    ext k
    simp [idx_apply, h]
  have hh := coeff_rename_mapDomain (Equiv.swap i j) (Equiv.swap i j).injective
    (q ^ r) (idx b u)
  simpa [count, hm, rename_q] using hh.symm

def inc (u : Col → ℕ) (i : Col) : Col → ℕ := fun j => u j + if j = i then 1 else 0

lemma idx_inc (b : ℕ) (u : Col → ℕ) (i : Col) :
    idx b (inc u i) = idx b u + Finsupp.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [idx_apply, inc, h, Nat.add_assoc]

noncomputable def marked (r b : ℕ) (u : Col → ℕ) (i : Col) : ℚ :=
  coeff (idx b u) (q ^ r * X i)

lemma lower (r b : ℕ) (u v : Col → ℕ) (i : Col)
    (h : inc v i = u) : marked r b u i = count r b v := by
  subst u
  simp [marked, count, idx_inc]

lemma pointing (r b : ℕ) (u : Col → ℕ) (i : Col) :
    (b + (u i : ℚ) + 1) * count (r+1) b (inc u i) =
      (r+1 : ℚ) * ((∑ j : Col, marked r b u j) - marked r b u i) := by
  have hh := coeff_pderiv (i := i) (q^(r+1)) (idx b u)
  rw [pderiv_pow, deriv_q] at hh
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hh
  have hcast : (r+1 : P) = C ((r : ℚ)+1) := by simp
  rw [hcast, mul_assoc, coeff_C_mul, mul_sub, Finset.mul_sum, coeff_sub, coeff_sum] at hh
  simpa only [count, marked, idx_inc, idx_apply, Nat.cast_add, mul_comm] using hh.symm

lemma point_to (r b : ℕ) (u v : Col → ℕ) (i j k : Col) (a : ℕ)
    (ha : u i = a) (hp : ∀ z, v z = inc u i ((Equiv.swap j k) z)) :
    (b + (a : ℚ) + 1) * count (r+1) b v =
      (r+1 : ℚ) * ((∑ z : Col, marked r b u z) - marked r b u i) := by
  rw [← ha, ← perm_count r.succ b (inc u i) v j k hp]
  exact pointing r b u i

lemma lower_to (r b : ℕ) (u v : Col → ℕ) (i j k : Col)
    (hp : ∀ z, u z = inc (fun a => v ((Equiv.swap j k) a)) i z) :
    marked r b u i = count r b v := by
  rw [lower r b u _ i (funext hp).symm]
  exact (perm_count r b v _ j k (fun _ => rfl)).symm

def profile (h l : ℕ) (i : Col) : ℕ :=
  if i.val < h then 2 else if i.val < 6-l then 1 else 0

/-- The high, middle and low margins are b+2, b+1 and b, respectively. -/
noncomputable def nearCount (b h l : ℕ) : ℚ :=
  count (3*b + (6+h-l)/2) b (profile h l)

lemma sum_six (f : Col → ℚ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  <;> ring



def rowAt : Fin 15 → Row := ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}]
def rowEmbedding : Fin 15 ↪ Row := ⟨rowAt, by decide⟩

lemma goodRows : (Finset.univ : Finset Col).powersetCard 2 = Finset.univ.map rowEmbedding := by decide

noncomputable def rowMon (x : Row) : P := ∏ j ∈ x, X j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma rowSum : (∑ x ∈ (Finset.univ : Finset Col).powersetCard 2, rowMon x) = q := by
  rw [goodRows,Finset.sum_map]
  norm_num [rowEmbedding,rowAt,rowMon,Fin.sum_univ_succ,q,Fin.ext_iff]
  ring

lemma monRow (r : Row) : rowMon r = monomial (idx 0 (fun j => if j∈r then 1 else 0)) 1 := by
  classical
  have e : Finsupp.indicator r (fun _ _ => (1:ℕ)) = idx 0 (fun j => if j∈r then 1 else 0) := by
    ext j
    by_cases h : j ∈ r <;> simp [Finsupp.indicator,idx_apply,h]
  simpa only [rowMon,pow_one] using (prod_X_pow (fun _ : Col => 1) r).trans (congrArg (fun v => monomial v (1:ℚ)) e)

lemma count_arrays (n : ℕ) : count (3*n) n (fun _ => 0) = OMA.S_oeis_a172572.a n := by
  classical
  unfold count OMA.S_oeis_a172572.a
  rw [←rowSum, Finset.sum_pow', coeff_sum, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [monRow]
  rw [←monomial_sum_one,coeff_monomial]
  have eqn : (∑ i,idx 0 (fun j => if j∈f i then 1 else 0))=idx n (fun _=>0) ↔
      ∀ j, (Finset.univ.filter fun i=> j∈f i).card=n := by
    constructor
    · intro e j
      simpa only [Finset.sum_apply, Finsupp.finset_sum_apply,idx_apply,Finset.card_filter,Nat.zero_add,Nat.add_zero] using DFunLike.congr_fun e j
    · intro h
      ext j
      simpa only [Finset.sum_apply, Finsupp.finset_sum_apply,idx_apply,Finset.card_filter,Nat.zero_add,Nat.add_zero] using h j
  simp [eqn]


lemma diagonal (n : ℕ) : (OMA.S_oeis_a172572.a n : ℚ) = nearCount n 0 6 := by
  have hp : profile 0 6 = fun _ => 0 := by funext i; simp [profile]
  simpa [nearCount, hp] using (count_arrays n).symm



end BalaMargins

namespace BalaMargins
open MvPolynomial
lemma step_1_1 (b : ℕ) :
    (0 : ℚ) * (b+2) * nearCount b 1 1 + 1 * (b+1 : ℚ) * nearCount b 0 0 = (3*b+3 : ℚ) * ( 5 * nearCount b 0 2) := by
  have u0 := point_to (3*b+2) b (profile 0 1) (profile 1 1) 0 0 0 1 rfl (by decide)
  have u5 := point_to (3*b+2) b (profile 0 1) (profile 0 0) 5 5 5 0 rfl (by decide)
  have d0 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 0 4 0 (by decide)
  have d1 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 1 4 1 (by decide)
  have d2 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 2 4 2 (by decide)
  have d3 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 3 4 3 (by decide)
  have d4 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 4 4 4 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u5
  unfold nearCount
  linear_combination (0 : ℚ) * u0 + u5


lemma step_1_3 (b : ℕ) :
    (-2 : ℚ) * (b+2) * nearCount b 1 3 + 3 * (b+1 : ℚ) * nearCount b 0 2 = (3*b+2 : ℚ) * ( 5 * nearCount b 0 4) := by
  have u0 := point_to (3*b+1) b (profile 0 3) (profile 1 3) 0 0 0 1 rfl (by decide)
  have u3 := point_to (3*b+1) b (profile 0 3) (profile 0 2) 3 3 3 0 rfl (by decide)
  have u4 := point_to (3*b+1) b (profile 0 3) (profile 0 2) 4 3 4 0 rfl (by decide)
  have u5 := point_to (3*b+1) b (profile 0 3) (profile 0 2) 5 3 5 0 rfl (by decide)
  have d0 := lower_to (3*b+1) b (profile 0 3) (profile 0 4) 0 2 0 (by decide)
  have d1 := lower_to (3*b+1) b (profile 0 3) (profile 0 4) 1 2 1 (by decide)
  have d2 := lower_to (3*b+1) b (profile 0 3) (profile 0 4) 2 2 2 (by decide)
  simp only [sum_six, d0, d1, d2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u3 u4 u5
  unfold nearCount
  linear_combination (-2 : ℚ) * u0 + u3 + u4 + u5


lemma step_1_5 (b : ℕ) :
    (-4 : ℚ) * (b+2) * nearCount b 1 5 + 5 * (b+1 : ℚ) * nearCount b 0 4 = (3*b+1 : ℚ) * ( 5 * nearCount b 0 6) := by
  have u0 := point_to (3*b) b (profile 0 5) (profile 1 5) 0 0 0 1 rfl (by decide)
  have u1 := point_to (3*b) b (profile 0 5) (profile 0 4) 1 1 1 0 rfl (by decide)
  have u2 := point_to (3*b) b (profile 0 5) (profile 0 4) 2 1 2 0 rfl (by decide)
  have u3 := point_to (3*b) b (profile 0 5) (profile 0 4) 3 1 3 0 rfl (by decide)
  have u4 := point_to (3*b) b (profile 0 5) (profile 0 4) 4 1 4 0 rfl (by decide)
  have u5 := point_to (3*b) b (profile 0 5) (profile 0 4) 5 1 5 0 rfl (by decide)
  have d0 := lower_to (3*b) b (profile 0 5) (profile 0 6) 0 0 0 (by decide)
  simp only [sum_six, d0, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u1 u2 u3 u4 u5
  unfold nearCount
  linear_combination (-4 : ℚ) * u0 + u1 + u2 + u3 + u4 + u5


lemma step_2_0 (b : ℕ) :
    (1 : ℚ) * (b+2) * nearCount b 2 0 = (3*b+4 : ℚ) * ( 1 * nearCount b 0 0 + 4 * nearCount b 1 1) := by
  have u1 := point_to (3*b+3) b (profile 1 0) (profile 2 0) 1 1 1 1 rfl (by decide)
  have d0 := lower_to (3*b+3) b (profile 1 0) (profile 0 0) 0 0 0 (by decide)
  have d1 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 1 5 1 (by decide)
  have d2 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 2 5 2 (by decide)
  have d3 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 3 5 3 (by decide)
  have d4 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 4 5 4 (by decide)
  have d5 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 5 5 5 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1
  unfold nearCount
  linear_combination (1 : ℚ) * u1


lemma step_2_2 (b : ℕ) :
    (-1 : ℚ) * (b+2) * nearCount b 2 2 + 2 * (b+1 : ℚ) * nearCount b 1 1 = (3*b+3 : ℚ) * ( 1 * nearCount b 0 2 + 4 * nearCount b 1 3) := by
  have u1 := point_to (3*b+2) b (profile 1 2) (profile 2 2) 1 1 1 1 rfl (by decide)
  have u4 := point_to (3*b+2) b (profile 1 2) (profile 1 1) 4 4 4 0 rfl (by decide)
  have u5 := point_to (3*b+2) b (profile 1 2) (profile 1 1) 5 4 5 0 rfl (by decide)
  have d0 := lower_to (3*b+2) b (profile 1 2) (profile 0 2) 0 0 0 (by decide)
  have d1 := lower_to (3*b+2) b (profile 1 2) (profile 1 3) 1 3 1 (by decide)
  have d2 := lower_to (3*b+2) b (profile 1 2) (profile 1 3) 2 3 2 (by decide)
  have d3 := lower_to (3*b+2) b (profile 1 2) (profile 1 3) 3 3 3 (by decide)
  simp only [sum_six, d0, d1, d2, d3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1 u4 u5
  unfold nearCount
  linear_combination (-1 : ℚ) * u1 + u4 + u5


lemma step_2_4 (b : ℕ) :
    (-3 : ℚ) * (b+2) * nearCount b 2 4 + 4 * (b+1 : ℚ) * nearCount b 1 3 = (3*b+2 : ℚ) * ( 1 * nearCount b 0 4 + 4 * nearCount b 1 5) := by
  have u1 := point_to (3*b+1) b (profile 1 4) (profile 2 4) 1 1 1 1 rfl (by decide)
  have u2 := point_to (3*b+1) b (profile 1 4) (profile 1 3) 2 2 2 0 rfl (by decide)
  have u3 := point_to (3*b+1) b (profile 1 4) (profile 1 3) 3 2 3 0 rfl (by decide)
  have u4 := point_to (3*b+1) b (profile 1 4) (profile 1 3) 4 2 4 0 rfl (by decide)
  have u5 := point_to (3*b+1) b (profile 1 4) (profile 1 3) 5 2 5 0 rfl (by decide)
  have d0 := lower_to (3*b+1) b (profile 1 4) (profile 0 4) 0 0 0 (by decide)
  have d1 := lower_to (3*b+1) b (profile 1 4) (profile 1 5) 1 1 1 (by decide)
  simp only [sum_six, d0, d1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1 u2 u3 u4 u5
  unfold nearCount
  linear_combination (-3 : ℚ) * u1 + u2 + u3 + u4 + u5


lemma step_3_1 (b : ℕ) :
    (0 : ℚ) * (b+2) * nearCount b 3 1 + 1 * (b+1 : ℚ) * nearCount b 2 0 = (3*b+4 : ℚ) * ( 2 * nearCount b 1 1 + 3 * nearCount b 2 2) := by
  have u2 := point_to (3*b+3) b (profile 2 1) (profile 3 1) 2 2 2 1 rfl (by decide)
  have u5 := point_to (3*b+3) b (profile 2 1) (profile 2 0) 5 5 5 0 rfl (by decide)
  have d0 := lower_to (3*b+3) b (profile 2 1) (profile 1 1) 0 1 0 (by decide)
  have d1 := lower_to (3*b+3) b (profile 2 1) (profile 1 1) 1 1 1 (by decide)
  have d2 := lower_to (3*b+3) b (profile 2 1) (profile 2 2) 2 4 2 (by decide)
  have d3 := lower_to (3*b+3) b (profile 2 1) (profile 2 2) 3 4 3 (by decide)
  have d4 := lower_to (3*b+3) b (profile 2 1) (profile 2 2) 4 4 4 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u2 u5
  unfold nearCount
  linear_combination (0 : ℚ) * u2 + u5


lemma step_3_3 (b : ℕ) :
    (-2 : ℚ) * (b+2) * nearCount b 3 3 + 3 * (b+1 : ℚ) * nearCount b 2 2 = (3*b+3 : ℚ) * ( 2 * nearCount b 1 3 + 3 * nearCount b 2 4) := by
  have u2 := point_to (3*b+2) b (profile 2 3) (profile 3 3) 2 2 2 1 rfl (by decide)
  have u3 := point_to (3*b+2) b (profile 2 3) (profile 2 2) 3 3 3 0 rfl (by decide)
  have u4 := point_to (3*b+2) b (profile 2 3) (profile 2 2) 4 3 4 0 rfl (by decide)
  have u5 := point_to (3*b+2) b (profile 2 3) (profile 2 2) 5 3 5 0 rfl (by decide)
  have d0 := lower_to (3*b+2) b (profile 2 3) (profile 1 3) 0 1 0 (by decide)
  have d1 := lower_to (3*b+2) b (profile 2 3) (profile 1 3) 1 1 1 (by decide)
  have d2 := lower_to (3*b+2) b (profile 2 3) (profile 2 4) 2 2 2 (by decide)
  simp only [sum_six, d0, d1, d2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u2 u3 u4 u5
  unfold nearCount
  linear_combination (-2 : ℚ) * u2 + u3 + u4 + u5


lemma step_4_0 (b : ℕ) :
    (1 : ℚ) * (b+2) * nearCount b 4 0 = (3*b+5 : ℚ) * ( 3 * nearCount b 2 0 + 2 * nearCount b 3 1) := by
  have u3 := point_to (3*b+4) b (profile 3 0) (profile 4 0) 3 3 3 1 rfl (by decide)
  have d0 := lower_to (3*b+4) b (profile 3 0) (profile 2 0) 0 2 0 (by decide)
  have d1 := lower_to (3*b+4) b (profile 3 0) (profile 2 0) 1 2 1 (by decide)
  have d2 := lower_to (3*b+4) b (profile 3 0) (profile 2 0) 2 2 2 (by decide)
  have d3 := lower_to (3*b+4) b (profile 3 0) (profile 3 1) 3 5 3 (by decide)
  have d4 := lower_to (3*b+4) b (profile 3 0) (profile 3 1) 4 5 4 (by decide)
  have d5 := lower_to (3*b+4) b (profile 3 0) (profile 3 1) 5 5 5 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u3
  unfold nearCount
  linear_combination (1 : ℚ) * u3


lemma step_4_2 (b : ℕ) :
    (-1 : ℚ) * (b+2) * nearCount b 4 2 + 2 * (b+1 : ℚ) * nearCount b 3 1 = (3*b+4 : ℚ) * ( 3 * nearCount b 2 2 + 2 * nearCount b 3 3) := by
  have u3 := point_to (3*b+3) b (profile 3 2) (profile 4 2) 3 3 3 1 rfl (by decide)
  have u4 := point_to (3*b+3) b (profile 3 2) (profile 3 1) 4 4 4 0 rfl (by decide)
  have u5 := point_to (3*b+3) b (profile 3 2) (profile 3 1) 5 4 5 0 rfl (by decide)
  have d0 := lower_to (3*b+3) b (profile 3 2) (profile 2 2) 0 2 0 (by decide)
  have d1 := lower_to (3*b+3) b (profile 3 2) (profile 2 2) 1 2 1 (by decide)
  have d2 := lower_to (3*b+3) b (profile 3 2) (profile 2 2) 2 2 2 (by decide)
  have d3 := lower_to (3*b+3) b (profile 3 2) (profile 3 3) 3 3 3 (by decide)
  simp only [sum_six, d0, d1, d2, d3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u3 u4 u5
  unfold nearCount
  linear_combination (-1 : ℚ) * u3 + u4 + u5


lemma step_5_1 (b : ℕ) :
    (0 : ℚ) * (b+2) * nearCount b 5 1 + 1 * (b+1 : ℚ) * nearCount b 4 0 = (3*b+5 : ℚ) * ( 4 * nearCount b 3 1 + 1 * nearCount b 4 2) := by
  have u4 := point_to (3*b+4) b (profile 4 1) (profile 5 1) 4 4 4 1 rfl (by decide)
  have u5 := point_to (3*b+4) b (profile 4 1) (profile 4 0) 5 5 5 0 rfl (by decide)
  have d0 := lower_to (3*b+4) b (profile 4 1) (profile 3 1) 0 3 0 (by decide)
  have d1 := lower_to (3*b+4) b (profile 4 1) (profile 3 1) 1 3 1 (by decide)
  have d2 := lower_to (3*b+4) b (profile 4 1) (profile 3 1) 2 3 2 (by decide)
  have d3 := lower_to (3*b+4) b (profile 4 1) (profile 3 1) 3 3 3 (by decide)
  have d4 := lower_to (3*b+4) b (profile 4 1) (profile 4 2) 4 4 4 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u4 u5
  unfold nearCount
  linear_combination (0 : ℚ) * u4 + u5


lemma step_6_0 (b : ℕ) :
    (1 : ℚ) * (b+2) * nearCount b 6 0 = (3*b+6 : ℚ) * ( 5 * nearCount b 4 0) := by
  have u5 := point_to (3*b+5) b (profile 5 0) (profile 6 0) 5 5 5 1 rfl (by decide)
  have d0 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 0 4 0 (by decide)
  have d1 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 1 4 1 (by decide)
  have d2 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 2 4 2 (by decide)
  have d3 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 3 4 3 (by decide)
  have d4 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 4 4 4 (by decide)
  have d5 := lower_to (3*b+5) b (profile 5 0) (profile 5 1) 5 5 5 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u5
  unfold nearCount
  linear_combination (1 : ℚ) * u5


lemma shift_0 (b : ℕ) : nearCount (b+1) 0 0 = nearCount b 6 0 := by
  unfold nearCount count
  have he : idx (b+1) (profile 0 0) = idx b (profile 6 0) := by
    ext k
    fin_cases k <;> norm_num [idx_apply, profile] <;> omega
  rw [he]
  congr 2 <;> omega

lemma shift_2 (b : ℕ) : nearCount (b+1) 0 2 = nearCount b 4 0 := by
  unfold nearCount count
  have he : idx (b+1) (profile 0 2) = idx b (profile 4 0) := by
    ext k
    fin_cases k <;> norm_num [idx_apply, profile] <;> omega
  rw [he]
  congr 2 <;> omega

lemma shift_4 (b : ℕ) : nearCount (b+1) 0 4 = nearCount b 2 0 := by
  unfold nearCount count
  have he : idx (b+1) (profile 0 4) = idx b (profile 2 0) := by
    ext k
    fin_cases k <;> norm_num [idx_apply, profile] <;> omega
  rw [he]
  congr 2 <;> omega

lemma shift_6 (b : ℕ) : nearCount (b+1) 0 6 = nearCount b 0 0 := by
  unfold nearCount count
  have he : idx (b+1) (profile 0 6) = idx b (profile 0 0) := by
    ext k
    fin_cases k <;> norm_num [idx_apply, profile] <;> omega
  rw [he]
  congr 2 <;> omega


end BalaMargins

namespace BalaMargins
open OMA.S_oeis_a172572
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem recurrence : ∀ n : ℕ, 1 ≤ n →
      ((n : ℤ) + 2) * (n + 3) ^ 5 * (2 * n + 5) * (62 * n ^ 2 + 217 * n + 191) * a (n + 3) -
        9 * ((n : ℤ) + 2) * (3 * n + 7) * (3 * n + 8) *
          (5084 * n ^ 6 + 68634 * n ^ 5 + 383756 * n ^ 4 + 1137319 * n ^ 3 + 1884032 * n ^ 2 +
            1653960 * n + 601185) * a (n + 2) -
        9 * (3 * (n : ℤ) + 4) * (3 * n + 5) * (3 * n + 7) * (3 * n + 8) *
          (31372 * n ^ 5 + 313720 * n ^ 4 + 1227805 * n ^ 3 + 2354425 * n ^ 2 + 2220988 * n +
            827860) * a (n + 1) +
        20250 * ((n : ℤ) + 1) * (3 * n + 1) * (3 * n + 2) * (3 * n + 4) * (3 * n + 5) *
          (3 * n + 7) * (3 * n + 8) * (62 * n ^ 2 + 341 * n + 470) * a n = 0 := by
  intro n _
  apply (Int.cast_injective (α := ℚ))
  push_cast
  simp only [diagonal]
  have e011 := step_1_1 (n+0)
  have e013 := step_1_3 (n+0)
  have e015 := step_1_5 (n+0)
  have e020 := step_2_0 (n+0)
  have e022 := step_2_2 (n+0)
  have e024 := step_2_4 (n+0)
  have e031 := step_3_1 (n+0)
  have e033 := step_3_3 (n+0)
  have e040 := step_4_0 (n+0)
  have e042 := step_4_2 (n+0)
  have e051 := step_5_1 (n+0)
  have e060 := step_6_0 (n+0)
  have e113 := step_1_3 (n+1)
  have e115 := step_1_5 (n+1)
  have e120 := step_2_0 (n+1)
  have e122 := step_2_2 (n+1)
  have e124 := step_2_4 (n+1)
  have e131 := step_3_1 (n+1)
  have e133 := step_3_3 (n+1)
  have e140 := step_4_0 (n+1)
  have e142 := step_4_2 (n+1)
  have e151 := step_5_1 (n+1)
  have e160 := step_6_0 (n+1)
  simp only [Nat.add_zero,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero] at *
  try simp only [show n+3 = (n+2)+1 by omega, shift_6 (n+2)] at *
  try simp only [show n+3 = (n+2)+1 by omega, shift_4 (n+2)] at *
  try simp only [show n+3 = (n+2)+1 by omega, shift_2 (n+2)] at *
  try simp only [show n+3 = (n+2)+1 by omega, shift_0 (n+2)] at *
  try simp only [show n+2 = (n+1)+1 by omega, shift_6 (n+1)] at *
  try simp only [show n+2 = (n+1)+1 by omega, shift_4 (n+1)] at *
  try simp only [show n+2 = (n+1)+1 by omega, shift_2 (n+1)] at *
  try simp only [show n+2 = (n+1)+1 by omega, shift_0 (n+1)] at *
  try simp only [shift_6 n] at *
  try simp only [shift_4 n] at *
  try simp only [shift_2 n] at *
  try simp only [shift_0 n] at *
  apply (mul_left_cancel₀ (show (1 : ℚ) ≠ 0 by positivity))
  rw [mul_zero]
  linear_combination (-81*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(19*(n:ℚ)^2 + 49*(n:ℚ) + 32)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e011 +
    (-810*((n:ℚ) + 1)*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(6*(n:ℚ) + 7)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e013 +
    (-4050*((n:ℚ) + 1)*(3*(n:ℚ) + 2)*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e015 +
    (405*((n:ℚ) + 2)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(16*(n:ℚ)^2 + 47*(n:ℚ) + 35)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)/2) * e020 +
    (405*((n:ℚ) + 2)*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(7*(n:ℚ) + 9)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e022 +
    (4050*((n:ℚ) + 1)*((n:ℚ) + 2)*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e024 +
    (-405*((n:ℚ) + 2)^2*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(9*(n:ℚ) + 13)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e031 +
    (-1350*((n:ℚ) + 2)^2*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e033 +
    (1350*((n:ℚ) + 2)^3*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e040 +
    (1350*((n:ℚ) + 2)^3*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e042 +
    (-1350*((n:ℚ) + 2)^4*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e051 +
    (-9*((n:ℚ) + 2)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(5828*(n:ℚ)^5 + 63922*(n:ℚ)^4 + 277238*(n:ℚ)^3 + 594057*(n:ℚ)^2 + 628820*(n:ℚ) + 263115)/2) * e060 +
    (-45*((n:ℚ) + 2)^2*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)*(114*(n:ℚ)^2 + 625*(n:ℚ) + 859)/2) * e113 +
    (-45*((n:ℚ) + 2)^2*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e115 +
    (45*((n:ℚ) + 2)*((n:ℚ) + 3)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)*(14*(n:ℚ)^3 + 108*(n:ℚ)^2 + 277*(n:ℚ) + 236)/2) * e120 +
    (45*((n:ℚ) + 2)*((n:ℚ) + 3)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(20*(n:ℚ)^2 + 109*(n:ℚ) + 149)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e122 +
    (45*((n:ℚ) + 2)^2*((n:ℚ) + 3)*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e124 +
    (-45*((n:ℚ) + 2)*((n:ℚ) + 3)^2*(3*(n:ℚ) + 8)*(8*(n:ℚ)^2 + 43*(n:ℚ) + 58)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e131 +
    (-15*((n:ℚ) + 2)*((n:ℚ) + 3)^2*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e133 +
    (15*((n:ℚ) + 2)*((n:ℚ) + 3)^3*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e140 +
    (15*((n:ℚ) + 2)*((n:ℚ) + 3)^3*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e142 +
    (-15*((n:ℚ) + 2)*((n:ℚ) + 3)^4*(2*(n:ℚ) + 5)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e151 +
    (((n:ℚ) + 2)*((n:ℚ) + 3)^4*(2*(n:ℚ) + 5)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)) * e160
end BalaMargins
#print axioms BalaMargins.recurrence
