import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2

/-!
# A reciprocal symmetry reduction for symmetric modular progression-free sets

The parent reduction of @Pixelstorm44 (PR 37554) extracts additive reflection symmetry using
a popular sum. Here averaging products of equal quadratic character gives a popular nonzero square.
Dilation by its square root produces a set closed under both negation and ordinary inversion.
In the field convention zero is fixed. The finite
estimate is sharp for the full field. Its proof is elementary fiber counting, including
the fixed zero separately. The remaining hypothesis is a quantitative progression bound on
sets having both symmetries. PR 41678 instead transfers integer estimates for different lengths.
The September 2026 preprint *Quasipolynomial Bounds for Arithmetic Progressions*, Theorem 1.1,
claims a stronger unrestricted interval bound. This reduction formalizes the elementary
symmetry restriction; it does not prove the asymptotic estimate.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R2

open Finset
open scoped BigOperators

/-- Sharp finite extraction for the commuting negation and reciprocal symmetries. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ A : Finset (ZMod p), (∀ x ∈ A, -x ∈ A) →
    ∃ v : ZMod p, v ≠ 0 ∧ ∃ B : Finset (ZMod p), (∀ x ∈ B, v * x ∈ A) ∧
      (∀ x ∈ B, -x ∈ B) ∧ (∀ x ∈ B, x⁻¹ ∈ B) ∧ A.card ^ 2 ≤ p * B.card

/-- The prime-field estimate on sets closed under both symmetries. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ A : Finset (ZMod p),
      (∀ x ∈ A, -x ∈ A) → (∀ x ∈ A, x⁻¹ ∈ A) →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ A) →
        (A.card : ℝ) ≤ C * p * Real.exp (-c * (Real.log (Real.log p)) ^ (1 + η))

theorem reciprocal_core (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (A : Finset (ZMod p))
    (hs : ∀ x ∈ A, -x ∈ A) :
    ∃ v : ZMod p, v ≠ 0 ∧ ∃ B ⊆ A, (∀ x ∈ B, -x ∈ B) ∧
      (∀ x ∈ B, (v * v) * x⁻¹ ∈ B) ∧ A.card ^ 2 ≤ p * B.card := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let U : Finset (ZMod p) := univ.erase 0
  let S := A.erase 0
  let χ := quadraticChar (ZMod p)
  let Q := U.filter (fun v => χ v = 1)
  let P := S.filter (fun v => χ v = 1)
  let M := S.filter (fun v => χ v ≠ 1)
  let E := (P ×ˢ P) ∪ (M ×ˢ M)
  let f : ZMod p × ZMod p → ZMod p := fun z => z.1 * z.2
  let D := fun v : ZMod p => E.filter (fun z => f z = v)
  have hQ : Q.Nonempty := ⟨1, by simp [Q, U, χ]⟩
  obtain ⟨u, hQu, hmax⟩ := Q.exists_max_image (fun v => (D v).card) hQ
  have hpU := (mem_filter.mp hQu)
  have hu0 : u ≠ 0 := (mem_erase.mp hpU.1).1
  obtain ⟨v, hv⟩ := (quadraticChar_one_iff_isSquare hu0).mp hpU.2
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv; exact hu0 hv
  have hcast : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨w, hw⟩ := quadraticChar_exists_neg_one (F := ZMod p) hcast
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hnegQ : Q.card ≤ (U.filter (fun a => χ a ≠ 1)).card := by
    apply card_le_card_of_injOn (fun a => w*a)
    · intro a ha
      obtain ⟨haU, haχ⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero hw0 (mem_erase.mp haU).1, mem_univ _⟩, ?_⟩
      change χ (w * a) ≠ 1
      rw [map_mul, haχ, mul_one]
      simp [χ, hw]
    · intro x hx y hy he
      exact mul_left_cancel₀ hw0 he
  have hUle : 2 * Q.card ≤ U.card := by
    have ht := card_filter_add_card_filter_not (s := U) (fun a => χ a = 1)
    calc
      2 * Q.card = Q.card + Q.card := by omega
      _ ≤ Q.card + (U.filter (fun a => χ a ≠ 1)).card := Nat.add_le_add_left hnegQ _
      _ = U.card := ht
  have hS := card_filter_add_card_filter_not (s := S) (fun a => χ a = 1)
  change P.card + M.card = S.card at hS
  have hdj : Disjoint (P ×ˢ P) (M ×ˢ M) := by
    apply disjoint_left.mpr
    intro z hpz hmz
    exact (mem_filter.mp (mem_product.mp hmz).1).2 ((mem_filter.mp (mem_product.mp hpz).1).2)
  have hE : E.card = P.card ^ 2 + M.card ^ 2 := by simp [E, card_union_of_disjoint hdj, sq]
  have htotalE : S.card ^ 2 ≤ 2 * E.card := by
    zify at hE hS ⊢
    rw [← hS, hE]
    nlinarith [sq_nonneg ((P.card : ℤ) - M.card)]
  have hpairs {z : ZMod p × ZMod p} (hz : z ∈ E) :
      z.1 ∈ S ∧ z.2 ∈ S ∧ χ z.1 = χ z.2 := by
    rcases mem_union.mp hz with h | h
    · obtain ⟨hx,hy⟩ := mem_product.mp h
      exact ⟨(mem_filter.mp hx).1, (mem_filter.mp hy).1, (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
    · obtain ⟨hx,hy⟩ := mem_product.mp h
      obtain ⟨hxS,hxχ⟩ := mem_filter.mp hx
      obtain ⟨hyS,hyχ⟩ := mem_filter.mp hy
      exact ⟨hxS, hyS, ((quadraticChar_eq_neg_one_iff_not_one (mem_erase.mp hxS).1).mpr hxχ).trans
        ((quadraticChar_eq_neg_one_iff_not_one (mem_erase.mp hyS).1).mpr hyχ).symm⟩
  have hm : ∀ z ∈ E, f z ∈ Q := by
    intro z hz
    obtain ⟨hx,hy,heq⟩ := hpairs hz
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp hx).1 (mem_erase.mp hy).1, mem_univ _⟩, ?_⟩
    change χ (z.1 * z.2) = 1
    rw [map_mul, heq, ← sq]
    exact quadraticChar_sq_one (mem_erase.mp hy).1
  have hcount' : E.card ≤ Q.card * (D u).card := calc
    _ = ∑ v ∈ Q, (D v).card := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _ ∈ Q, (D u).card := sum_le_sum (fun v hv => hmax v hv)
    _ = _ := by simp
  have hcount : S.card ^ 2 ≤ U.card * (D u).card := calc
    _ ≤ 2 * E.card := htotalE
    _ ≤ 2 * (Q.card * (D u).card) := Nat.mul_le_mul_left 2 hcount'
    _ = (2 * Q.card) * (D u).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hUle
  let B := A.filter (fun x => u*x⁻¹ ∈ A)
  have closed : ∀ x ∈ B, u * x⁻¹ ∈ B := by
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxB, ?_⟩
    have he : u * (u * x⁻¹)⁻¹ = x := by
      rw [mul_inv_rev, inv_inv]
      calc
        _ = x * (u * u⁻¹) := by ac_rfl
        _ = x := by simp [hu0]
    rwa [he]
  have neg : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    obtain ⟨hxA, hxiA⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs x hxA, by simpa using hs _ hxiA⟩
  refine ⟨v, hv0, B, filter_subset _ _, neg, by simpa only [← hv] using closed, ?_⟩
  have inj : (D u).card ≤ (B.erase 0).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      obtain ⟨hx,hy,_⟩ := hpairs hz
      have hex : z.1 * z.2 = u := he
      apply mem_erase.mpr
      refine ⟨(mem_erase.mp hx).1, mem_filter.mpr ⟨(mem_erase.mp hx).2, ?_⟩⟩
      rw [← hex]
      have he : z.1 * z.2 * z.1⁻¹ = z.2 := by
        calc
          _ = z.2 * (z.1 * z.1⁻¹) := by ac_rfl
          _ = _ := by simp [(mem_erase.mp hx).1]
      rw [he]
      exact (mem_erase.mp hy).2
    · intro x hx y hy heq
      have hxx : x.1 ≠ 0 := (mem_erase.mp (hpairs (mem_filter.mp hx).1).1).1
      have hx' : x.1 * x.2 = u := (mem_filter.mp hx).2
      have hy' : y.1 * y.2 = u := (mem_filter.mp hy).2
      exact Prod.ext heq (mul_left_cancel₀ hxx (by rw [hx', heq, hy']))
  have hUcard : U.card + 1 = p := by simpa [U, ZMod.card] using (card_erase_add_one (s := (univ : Finset (ZMod p))) (mem_univ (0 : ZMod p)))
  have htotal := hcount.trans (Nat.mul_le_mul_left U.card inj)
  by_cases hz : (0 : ZMod p) ∈ A
  · have hB : (0 : ZMod p) ∈ B := mem_filter.mpr ⟨hz, by simpa using hz⟩
    have ha : S.card + 1 = A.card := card_erase_add_one hz
    have hb := card_erase_add_one hB
    zify at htotal ha hb hUcard ⊢
    have hmean : 2 * (S.card : ℤ) ≤ (U.card : ℤ) + (B.erase 0).card := by
      by_contra! hlt
      have hsq := mul_self_lt_mul_self (show (0 : ℤ) ≤ (U.card : ℤ) + (B.erase 0).card by positivity) hlt
      nlinarith [sq_nonneg ((U.card : ℤ) - (B.erase 0).card)]
    rw [← ha, ← hb, ← hUcard]
    nlinarith
  · have hsA : S = A := erase_eq_of_notMem hz
    rw [hsA] at htotal
    exact htotal.trans (Nat.mul_le_mul (by omega) (card_le_card (erase_subset _ _)))

theorem ordinary_core : H1 := by
  intro p hp hp3 A hs
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv, S, hSA, hn, hi, hsize⟩ := reciprocal_core p hp hp3 A hs
  let B := S.image (fun x => v⁻¹ * x)
  have memB (x : ZMod p) : x ∈ B ↔ v*x ∈ S := by
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      simpa [← mul_assoc, hv] using hy
    · intro hx
      exact mem_image.mpr ⟨v*x, hx, by simp [hv]⟩
  refine ⟨v, hv, B, fun x hx => hSA ((memB x).mp hx), ?_, ?_, ?_⟩
  · intro x hx
    apply (memB _).mpr
    simpa using hn _ ((memB x).mp hx)
  · intro x hx
    apply (memB _).mpr
    have h := hi _ ((memB x).mp hx)
    rw [mul_inv_rev] at h
    have he : v * v * (x⁻¹ * v⁻¹) = v * x⁻¹ := by
      calc
        _ = (v * x⁻¹) * (v * v⁻¹) := by ac_rfl
        _ = _ := by simp [hv]
    rwa [he] at h
  · have hcard : B.card = S.card := card_image_of_injective _ (fun x y h => mul_left_cancel₀ (inv_ne_zero hv) h)
    simpa [hcard] using hsize

theorem transfer_decay {C c t a b p : ℝ} (hC : 0 < C)
    (ha : 0 ≤ a) (hp : 0 < p) (hsq : a^2 ≤ p*b)
    (hb : b ≤ C*p*Real.exp (-c*t)) :
    a ≤ (C+1)*p*Real.exp (-(c/2)*t) := by
  set u := Real.exp (-(c/2)*t) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have he : Real.exp (-c*t) = u^2 := by
    rw [hu, pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hb
  have hsum : C ≤ (C+1)^2 := by nlinarith [sq_nonneg C]
  have hscaled := mul_le_mul_of_nonneg_right hsum (sq_nonneg (p*u))
  have hbound := hsq.trans (mul_le_mul_of_nonneg_left hb hp.le)
  have hfinal : a^2 ≤ ((C+1)*p*u)^2 := by nlinarith only [hbound, hscaled]
  have hr : 0 ≤ (C+1)*p*u := by positivity
  exact (sq_le_sq₀ ha hr).mp hfinal

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2.H1 := by
  intro extract restricted k hk
  obtain ⟨C, c, η, hC, hc, hη, hrest⟩ := restricted k hk
  refine ⟨C + 1, c / 2, η, by positivity, by positivity, hη, ?_⟩
  intro p hp hp3 A hs hAP
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv, B, hBA, hsB, hiB, hsize⟩ := extract p hp hp3 A hs
  have hB := hrest p hp hp3 B hsB hiB (by
    rintro ⟨a, d, hd, hall⟩
    refine hAP ⟨v * a, v * d, mul_ne_zero hv hd, fun i hi => ?_⟩
    have he : v * a + (i : ZMod p) * (v * d) = v * (a + (i : ZMod p) * d) := by ring
    rw [he]
    exact hBA _ (hall i hi))
  apply transfer_decay hC (Nat.cast_nonneg A.card) (by exact_mod_cast hp.pos) _ hB
  exact_mod_cast hsize

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R2
