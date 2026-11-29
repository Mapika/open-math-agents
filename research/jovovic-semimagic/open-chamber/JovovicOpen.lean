import OMAStatements.S_oeis_a052281

/-! Reduction of Vladeta Jovovic’s lex-minimal symmetric semimagic-matrix conjecture (OEIS A052281). Separate the open six-dimensional region with automatic canonicity from its boundary. -/
namespace OMA.R_oeis_a052281_R1
open OMA.S_oeis_a052281
noncomputable section

/-- Ordinary generating series of the strictly positive off-diagonal chamber. -/
def H1 : Prop :=
  let R (n : ℕ) := {x : Fin 6 → ℕ | (0 < x 0 ∧ x 0<x 1 ∧ x 1<x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4<x 1+x 2 ∧ x 3+x 5<x 0+x 2 ∧ x 4+x 5<x 0+x 1) ∧ x 0+x 1+x 2=n}
  let X := (PowerSeries.X : PowerSeries ℤ)
  (PowerSeries.mk fun n : ℕ => ((R n).ncard : ℤ)) * ((1-X)^6*(1+X)^4*(1+X+X^2)^4) = X^6 * (2 + 7*X + 16*X^2 + 40*X^3 + 81*X^4 + 104*X^5 + 100*X^6 + 85*X^7 + 60*X^8 + 29*X^9 + 11*X^10 + 4*X^11 + X^12)

/-- Generating series on the remaining comparison walls, with the literal permutation condition. -/
def H2 : Prop :=
  let M (x : Fin 6 → ℕ) : Fin 4 → Fin 4 → ℕ :=
    ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]
  let B (n : ℕ) := {x : Fin 6 → ℕ | (x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧ ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M x (s i) (t j)) < flat (M x)) ∧ x 0+x 1+x 2=n ∧ ¬(0 < x 0 ∧ x 0<x 1 ∧ x 1<x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4<x 1+x 2 ∧ x 3+x 5<x 0+x 2 ∧ x 4+x 5<x 0+x 1)}
  let X := (PowerSeries.X : PowerSeries ℤ)
  (PowerSeries.mk fun n : ℕ => ((B n).ncard : ℤ)) * ((1-X)^5*(1+X)^4*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4*(1+X^3+X^6)) = (1 + 3*X + 6*X^2 + 11*X^3 + 23*X^4 + 49*X^5 + 96*X^6 + 169*X^7 + 268*X^8 + 381*X^9 + 495*X^10 + 609*X^11 + 685*X^12 + 724*X^13 + 741*X^14 + 704*X^15 + 625*X^16 + 538*X^17 + 416*X^18 + 288*X^19 + 185*X^20 + 98*X^21 + 35*X^22 + 8*X^23 - 4*X^24 - 6*X^25 - 2*X^26)

end
end OMA.R_oeis_a052281_R1

namespace OMA.R_oeis_a052281_R1
open OMA.S_oeis_a052281
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a052281.main := by
  classical
  intro h1 h2
  let Mat := Fin 4 → Fin 4 → ℕ
  let Z (n : ℕ) : Set Mat := {M | M ∈ S n ∧ M 0 0 = 0}
  let up (M : Mat) : Mat := fun i j => M i j + 1
  have flat_cons (M : Mat) : ∃ tail, flat M = M 0 0 :: tail := by
    refine ⟨_,rfl⟩
  have least_entry {n : ℕ} {M : Mat} (h : M ∈ S n) (i j : Fin 4) :
      M 0 0 ≤ M i j := by
    by_contra! hl
    let s := Equiv.swap (0 : Fin 4) i
    let t := Equiv.swap (0 : Fin 4) j
    obtain ⟨l,hl'⟩ := flat_cons (fun u v => M (s u) (t v))
    obtain ⟨r,hr'⟩ := flat_cons M
    apply h.2.2.2 s t
    rw [hl', hr', List.cons_lt_cons_iff]
    exact Or.inl (by simpa [s,t] using hl)
  have flat_up (M : Mat) : flat (up M) = (flat M).map (·+1) := by
    simp [flat, up, List.map_flatMap, List.map_map, Function.comp_def]
  have lex_up {l r : List ℕ} :
      l.map (·+1) < r.map (·+1) ↔ l < r := by
    induction l generalizing r with
    | nil => cases r <;> simp
    | cons x xs ih => cases r with
      | nil => simp
      | cons y ys => simp [List.cons_lt_cons_iff, ih]
  have shift (n : ℕ) (M : Mat) : up M ∈ S (n+4) ↔ M ∈ S n := by
    have rc (i : Fin 4) : (∑ j, up M i j) = (∑ j, M i j)+4 := by simp [up,Finset.sum_add_distrib]
    have cc (j : Fin 4) : (∑ i, up M i j) = (∑ i, M i j)+4 := by simp [up,Finset.sum_add_distrib]
    have lexeq (s t : Equiv.Perm (Fin 4)) :
        (flat (fun i j => up M (s i) (t j)) < flat (up M)) ↔
        flat (fun i j => M (s i) (t j)) < flat M := by
      change flat (up _) < _ ↔ _
      rw [flat_up, flat_up, lex_up]
    constructor
    · rintro ⟨hr,hc,hy,hl⟩
      exact ⟨fun i => Nat.add_right_cancel ((rc i).symm.trans (hr i)),
        fun j => Nat.add_right_cancel ((cc j).symm.trans (hc j)),
        fun i j => Nat.add_right_cancel (hy i j),
        fun s t cmp => hl s t ((lexeq s t).mpr cmp)⟩
    · rintro ⟨hr,hc,hy,hl⟩
      exact ⟨fun i => (rc i).trans (congrArg (·+4) (hr i)),
        fun j => (cc j).trans (congrArg (·+4) (hc j)),
        fun i j => congrArg (·+1) (hy i j),
        fun s t cmp => hl s t ((lexeq s t).mp cmp)⟩
  have finite_S (n : ℕ) : (S n).Finite := by
    apply (Set.finite_range (fun m : Fin 4 → Fin 4 → Fin (n+1) => fun i j => (m i j).val)).subset
    intro M h
    have hb (i j) : M i j ≤ n :=
      (Finset.single_le_sum (s:=Finset.univ) (f:=M i) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (h.1 i)
    exact ⟨fun i j => ⟨M i j, Nat.lt_succ_of_le (hb i j)⟩,rfl⟩
  have shift_count (n : ℕ) : a (n+4) = (Z (n+4)).ncard + a n := by
    have hinj : Function.Injective up := by
      intro M N h
      funext i j
      have := congrFun (congrFun h i) j
      simpa [up] using this
    have ds : Disjoint (Z (n+4)) (up '' S n) := by
      rw [Set.disjoint_left]
      rintro M h ⟨N,_,rfl⟩
      simpa [up] using h.2
    have decom : S (n+4) = Z (n+4) ∪ (up '' S n) := by
      ext M
      constructor
      · intro h
        by_cases h0 : M 0 0=0
        · exact Or.inl ⟨h,h0⟩
        · let N : Mat := fun i j => M i j - 1
          have he : up N = M := by
            funext i j
            have := least_entry h i j
            dsimp [up,N]; omega
          exact Or.inr ⟨N,(shift n N).mp (he ▸ h),he⟩
      · rintro (h | ⟨N,h,rfl⟩)
        · exact h.1
        · exact (shift n N).mpr h
    change (S (n+4)).ncard = _ + (S n).ncard
    rw [decom, Set.ncard_union_eq ds ((finite_S _).subset (fun _ h => h.1)) ((finite_S _).image _),
      hinj.injOn.ncard_image]
  have below_four {n : ℕ} (hn : n < 4) : Z n = S n := by
    ext M
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h,?_⟩
      have hr := h.1 0
      simp only [Fin.sum_univ_four] at hr
      have h1 := least_entry h 0 1
      have h2 := least_entry h 0 2
      have h3 := least_entry h 0 3
      omega
  have gf_shift : (PowerSeries.mk fun n : ℕ => (a n : ℤ)) * (1-PowerSeries.X^4) =
      PowerSeries.mk (fun n : ℕ => ((Z n).ncard : ℤ)) := by
    ext n
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
    simp only [PowerSeries.coeff_mk]
    split_ifs with h
    · have hc := shift_count (n-4)
      rw [Nat.sub_add_cancel h] at hc
      omega
    · rw [below_four (by omega : n<4),sub_zero]
      rfl
  let Six := Fin 6 → ℕ
  let entries (M : Mat) : Six := ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]
  let matrix (x : Six) : Mat :=
    ![![0, x 0, x 1, x 2],
      ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
      ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
      ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]
  let admissible (x : Six) : Prop :=
    x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧
    ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => matrix x (s i) (t j)) < flat (matrix x)
  let fiber (n : ℕ) : Set Six := {x | admissible x ∧ x 0+x 1+x 2=n}
  have entries_matrix (x : Six) : entries (matrix x) = x := by
    funext i; fin_cases i <;> rfl
  have symmetric_matrix (x : Six) (i j : Fin 4) : matrix x i j = matrix x j i := by
    fin_cases i <;> fin_cases j <;> rfl
  have fiber_matrix (n : ℕ) (x : Six) (h : x∈fiber n) : matrix x ∈ Z n := by
    obtain ⟨⟨h1,h2,h3,hlex⟩,hn⟩ := h
    have row (i : Fin 4) : ∑ j, matrix x i j = n := by
      rw [Fin.sum_univ_four]
      fin_cases i <;> simp [matrix] <;> omega
    exact ⟨⟨row,fun j => by rw [← row j]; exact Finset.sum_congr rfl (fun i _ => symmetric_matrix x i j),
      symmetric_matrix x,hlex⟩,rfl⟩
  have invert {n : ℕ} {M : Mat} (h : M ∈ Z n) :
      matrix (entries M) = M ∧ (entries M) ∈ fiber n := by
    obtain ⟨⟨rows,_,symmM,lexM⟩,h0⟩ := h
    have r0 := rows 0
    have r1 := rows 1
    have r2 := rows 2
    have r3 := rows 3
    simp only [Fin.sum_univ_four] at r0 r1 r2 r3
    simp only [h0,zero_add] at r0
    rw [symmM 1 0] at r1
    rw [symmM 2 0, symmM 2 1] at r2
    rw [symmM 3 0, symmM 3 1, symmM 3 2] at r3
    have inv : matrix (entries M) = M := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [matrix,entries] <;>
        first | exact (symmM _ _).symm | omega
    refine ⟨inv, ⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
    · change M 1 2+M 1 3 ≤ M 0 2+M 0 3; omega
    · change M 1 2+M 2 3 ≤ M 0 1+M 0 3; omega
    · change M 1 3+M 2 3 ≤ M 0 1+M 0 2; omega
    · simpa only [inv] using lexM
    · exact r0
  let coordinateEquiv (n : ℕ) : Z n ≃ fiber n := {
    toFun M := ⟨entries M.1,(invert M.2).2⟩
    invFun x := ⟨matrix x.1,fiber_matrix n x.1 x.2⟩
    left_inv M := Subtype.ext (invert M.2).1
    right_inv x := Subtype.ext (entries_matrix x.1) }
  have coord_count (n : ℕ) : (Z n).ncard = (fiber n).ncard := by
    exact (Set.ncard_congr' (coordinateEquiv n))
  let regular (x : Six) : Prop :=
    0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧
    0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4 < x 1+x 2 ∧
    x 3+x 5 < x 0+x 2 ∧ x 4+x 5 < x 0+x 1
  have perm_four (s : Equiv.Perm (Fin 4)) (hz : s 0=0) :
      1 < s 1 ∨ (s 1=1 ∧ 2 < s 2) ∨ s = Equiv.refl _ := by
    have ne10 : s 1 ≠ s 0 := s.injective.ne (by decide)
    have ne20 : s 2 ≠ s 0 := s.injective.ne (by decide)
    have ne21 : s 2 ≠ s 1 := s.injective.ne (by decide)
    have ne30 : s 3 ≠ s 0 := s.injective.ne (by decide)
    have ne31 : s 3 ≠ s 1 := s.injective.ne (by decide)
    have ne32 : s 3 ≠ s 2 := s.injective.ne (by decide)
    by_cases h1 : s 1 = 1
    · by_cases h2 : s 2 = 2
      · right; right
        have h3 : s 3=3 := by omega
        apply Equiv.ext; intro i; fin_cases i
        · exact hz
        · exact h1
        · exact h2
        · exact h3
      · right; left; exact ⟨h1,by omega⟩
    · left; omega
  have flat_literal (M : Mat) : flat M = [M 0 0, M 0 1, M 0 2, M 0 3, M 1 0, M 1 1, M 1 2, M 1 3, M 2 0, M 2 1, M 2 2, M 2 3, M 3 0, M 3 1, M 3 2, M 3 3] := rfl
  have not_lt_at {M : Mat} {s t : Equiv.Perm (Fin 4)}
      (h : M 0 0 < M (s 0) (t 0)) :
      ¬flat (fun i j => M (s i) (t j)) < flat M := by
    rw [flat_literal, flat_literal]
    rw [List.cons_lt_cons_iff]
    omega
  have canonical_of_strict (M : Mat)
      (hp : ∀ i j, i ≠ 0 ∨ j ≠ 0 → M 0 0 < M i j)
      (row : StrictMono (M 0)) (col : StrictMono (fun i => M i 0)) :
      ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => M (s i) (t j)) < flat M := by
    intro s t
    by_cases hs : s 0 = 0
    · by_cases ht : t 0 = 0
      · rcases perm_four t ht with h1 | ⟨h1,h2⟩ | rfl
        · have h := row h1
          rw [flat_literal, flat_literal]
          simp only [hs, ht, List.cons_lt_cons_self, List.cons_lt_cons_iff]; omega
        · have h := row h2
          rw [flat_literal, flat_literal]
          simp only [hs, ht, h1, List.cons_lt_cons_self, List.cons_lt_cons_iff]; omega
        · rcases perm_four s hs with h1 | ⟨h1,h2⟩ | rfl
          · have h := col h1
            rw [flat_literal, flat_literal]
            simp only [hs, Equiv.refl_apply, List.cons_lt_cons_self, List.cons_lt_cons_iff]
            dsimp at h; omega
          · have h := col h2
            rw [flat_literal, flat_literal]
            simp only [hs, h1, Equiv.refl_apply, List.cons_lt_cons_self, List.cons_lt_cons_iff]
            dsimp at h; omega
          · simp
      · exact not_lt_at (hp _ _ (Or.inr ht))
    · exact not_lt_at (hp _ _ (Or.inl hs))
  have regular_admissible (x : Six) (h : regular x) : admissible x := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
    have row : StrictMono (matrix x 0) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [matrix] at * <;> omega
    have col : StrictMono (fun i => matrix x i 0) := by
      simpa only [show (fun i => matrix x i 0) = matrix x 0 by funext i; fin_cases i <;> rfl] using row
    refine ⟨h6.le,h7.le,h8.le,canonical_of_strict _ ?_ row col⟩
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [matrix] at * <;> omega
  let R (n : ℕ) : Set Six := {x | regular x ∧ x 0+x 1+x 2=n}
  let B (n : ℕ) : Set Six := {x | admissible x ∧ x 0+x 1+x 2=n ∧ ¬regular x}
  let X := (PowerSeries.X : PowerSeries ℤ)
  let A : PowerSeries ℤ := PowerSeries.mk fun n : ℕ => (a n : ℤ)
  let U : PowerSeries ℤ := PowerSeries.mk fun n : ℕ => ((R n).ncard : ℤ)
  let V : PowerSeries ℤ := PowerSeries.mk fun n : ℕ => ((B n).ncard : ℤ)
  have hs : A*(1-X^4) = U+V := by
    rw [show A*(1-X^4) = _ from gf_shift]
    ext n
    have hR : R n ⊆ fiber n := fun x h => ⟨regular_admissible _ h.1,h.2⟩
    have hB : B n ⊆ fiber n := fun x h => ⟨h.1,h.2.1⟩
    have hdis : Disjoint (R n) (B n) := Set.disjoint_left.mpr fun _ h h' => h'.2.2 h.1
    have part : fiber n = R n ∪ B n := by
      ext x; constructor
      · rintro ⟨ha,hd⟩
        by_cases hh : regular x
        · exact Or.inl ⟨hh,hd⟩
        · exact Or.inr ⟨ha,hd,hh⟩
      · exact fun h => h.elim (hR ·) (hB ·)
    have hz : (Z n).Finite := (finite_S n).subset (fun _ h => h.1)
    have hf : (fiber n).Finite := by
      apply (hz.image entries).subset
      intro x hx
      exact ⟨matrix x, fiber_matrix n x hx,entries_matrix x⟩
    simp only [U,V,PowerSeries.coeff_mk,map_add]
    exact_mod_cast (coord_count n).trans (part ▸ Set.ncard_union_eq hdis (hf.subset hR) (hf.subset hB))
  change U * ((1-X)^6*(1+X)^4*(1+X+X^2)^4) = X^6 * (2 + 7*X + 16*X^2 + 40*X^3 + 81*X^4 + 104*X^5 + 100*X^6 + 85*X^7 + 60*X^8 + 29*X^9 + 11*X^10 + 4*X^11 + X^12) at h1
  change V * ((1-X)^5*(1+X)^4*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4*(1+X^3+X^6)) = (1 + 3*X + 6*X^2 + 11*X^3 + 23*X^4 + 49*X^5 + 96*X^6 + 169*X^7 + 268*X^8 + 381*X^9 + 495*X^10 + 609*X^11 + 685*X^12 + 724*X^13 + 741*X^14 + 704*X^15 + 625*X^16 + 538*X^17 + 416*X^18 + 288*X^19 + 185*X^20 + 98*X^21 + 35*X^22 + 8*X^23 - 4*X^24 - 6*X^25 - 2*X^26) at h2
  change A * ((1-X)*(1-X^3)^2*(1-X^4)^2*(1-X^6)*(1-X^9)) = (1 + 2*X^2 + X^3 + 8*X^4 + 9*X^5 + 23*X^6 + 23*X^7 + 43*X^8 + 42*X^9 + 60*X^10 + 59*X^11 + 70*X^12 + 65*X^13 + 76*X^14 + 59*X^15 + 64*X^16 + 48*X^17 + 45*X^18 + 28*X^19 + 33*X^20 + 15*X^21 + 17*X^22 + 9*X^23 + 6*X^24 + 3*X^25 + X^26)
  have hn : (1+X)^2 ≠ 0 := by
    intro h
    have hh := congrArg (PowerSeries.constantCoeff (R:=ℤ)) h
    norm_num [X] at hh
  apply mul_right_cancel₀ hn
  calc
    _ = (A*(1-X^4)) * (((1-X)^6*(1+X)^4*(1+X+X^2)^4)*((1+X^2)*(1-X+X^2)*(1+X^3+X^6))) := by ring
    _ = (U*((1-X)^6*(1+X)^4*(1+X+X^2)^4)) * ((1+X^2)*(1-X+X^2)*(1+X^3+X^6)) + (V*((1-X)^5*(1+X)^4*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4*(1+X^3+X^6))) * (1-X) := by rw [hs]; ring
    _ = _ := by rw [h1,h2]; ring

end OMA.R_oeis_a052281_R1

/-! Exact open-chamber enumeration for Vladeta Jovovic’s symmetric semimagic matrices. A fixed first row has a box and three disjoint families of rectangular fibers. Their binomial generating series give the closed rational expression. -/

namespace JovovicOpen

abbrev Triple := ℕ × ℕ × ℕ

def admissible (a b c : ℕ) (z : Triple) : Prop :=
  0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧
  z.1 + z.2.1 < b + c ∧ z.1 + z.2.2 < a + c ∧ z.2.1 + z.2.2 < a + b

abbrev Box (c b a : ℕ) := Fin c × Fin b × Fin a
abbrev Slice (u v : ℕ) := (t : Fin u) × (Fin (v-t.val) × Fin (u-t.val))
abbrev Packet (A B C : ℕ) :=
  Box C B A ⊕ (Slice A B ⊕ (Slice A C ⊕ Slice B C))

def decode (A B C : ℕ) : Packet A B C → Triple
  | .inl (i,j,k) => (i.val+1,j.val+1,k.val+1)
  | .inr (.inl ⟨t,j,k⟩) => (C+1+t.val,j.val+1,k.val+1)
  | .inr (.inr (.inl ⟨t,i,k⟩)) => (i.val+1,B+1+t.val,k.val+1)
  | .inr (.inr (.inr ⟨t,i,j⟩)) => (i.val+1,j.val+1,A+1+t.val)

private theorem decode_ok {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) (u : Packet A B C) :
    admissible (A+1) (B+1) (C+1) (decode A B C u) := by
  rcases u with ⟨i,j,k⟩ | (⟨t,j,k⟩ | (⟨t,i,k⟩ | ⟨t,i,j⟩)) <;>
    simp [decode, admissible] <;> omega

private theorem decode_onto {A B C : ℕ}
    (z : Triple) (hz : admissible (A+1) (B+1) (C+1) z) :
    ∃ u : Packet A B C, decode A B C u = z := by
  rcases z with ⟨d,e,f⟩
  simp only [admissible] at hz
  by_cases hd : C < d
  · let t : Fin A := ⟨d - (C+1), by omega⟩
    refine ⟨.inr (.inl ⟨t, ⟨e-1, ?_⟩, ⟨f-1, ?_⟩⟩), ?_⟩ <;> simp [t, decode] <;> omega
  by_cases he : B < e
  · let t : Fin A := ⟨e - (B+1), by omega⟩
    refine ⟨.inr (.inr (.inl ⟨t, ⟨d-1, ?_⟩, ⟨f-1, ?_⟩⟩)), ?_⟩ <;> simp [t, decode] <;> omega
  by_cases hf : A < f
  · let t : Fin B := ⟨f - (A+1), by omega⟩
    refine ⟨.inr (.inr (.inr ⟨t, ⟨d-1, ?_⟩, ⟨e-1, ?_⟩⟩)), ?_⟩ <;> simp [t, decode] <;> omega
  exact ⟨.inl (⟨d-1, by omega⟩,⟨e-1, by omega⟩,⟨f-1, by omega⟩),
    by simp [decode]; omega⟩

private theorem decode_inj {A B C : ℕ} : Function.Injective (decode A B C) := by
  intro x y eq
  rcases x with ⟨i,j,k⟩ | (⟨t,j,k⟩ | (⟨t,i,k⟩ | ⟨t,i,j⟩)) <;>
    rcases y with ⟨i',j',k'⟩ | (⟨t',j',k'⟩ | (⟨t',i',k'⟩ | ⟨t',i',j'⟩)) <;>
    simp [decode] at eq ⊢ <;> try omega
  all_goals
    have h : t = t' := Fin.ext (by omega)
    subst t'
    simp [Prod.ext_iff, Fin.ext_iff]
    omega

private noncomputable def equivFiber {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    Packet A B C ≃ {z : Triple // admissible (A+1) (B+1) (C+1) z} :=
  Equiv.ofBijective (fun u => ⟨decode _ _ _ u, decode_ok hAB hBC u⟩) <| by
    refine ⟨fun _ _ h => decode_inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨u,hu⟩ := decode_onto z hz
    exact ⟨u, Subtype.ext hu⟩

def rectangles (u v : ℕ) : ℕ := ∑ t : Fin u, (v-t.val)*(u-t.val)

theorem fiber_count {A B C : ℕ} (hAB : A ≤ B) (hBC : B ≤ C) :
    Nat.card {z : Triple // admissible (A+1) (B+1) (C+1) z} =
      C*(B*A) + (rectangles A B + (rectangles A C + rectangles B C)) := by
  rw [← Nat.card_congr (equivFiber hAB hBC)]
  simp [Packet, Box, Slice, rectangles, Nat.card_eq_fintype_card, Fintype.card_sigma]

private lemma rectangles_succ (u v : ℕ) : rectangles (u+1) (v+1) =
    (u+1)*(v+1) + rectangles u v := by
  simp [rectangles, Fin.sum_univ_succ, Nat.mul_comm]

theorem rectangles_cubic (u v : ℕ) (huv : u ≤ v) :
    6*rectangles u v + u*(u+1)*u = u*(u+1)*(3*v+1) := by
  induction u generalizing v with
  | zero => simp [rectangles]
  | succ u ih =>
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
    rw [rectangles_succ]
    have h := ih v (by omega)
    nlinarith only [h]

end JovovicOpen

namespace JovovicOpen

def strict (x : Fin 6 → ℕ) : Prop :=
  0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧
  x 3+x 4 < x 1+x 2 ∧ x 3+x 5 < x 0+x 2 ∧ x 4+x 5 < x 0+x 1

def weight (u v w : ℕ) : ℕ :=
  let A := u
  let B := u+v+1
  let C := u+v+w+2
  C*(B*A) + (rectangles A B + (rectangles A C + rectangles B C))

abbrev OpenRows (n : ℕ) := {x : Fin 6 → ℕ // strict x ∧ x 0+x 1+x 2=n}
abbrev U (n : ℕ) := Fin (n / 3 + 1)
abbrev V (n u : ℕ) := Fin ((n-3*u)/2+1)
def W (n u v : ℕ) := n-3*u-2*v
abbrev FiberAt (n u v : ℕ) :=
  {z : Triple // admissible (u+1) (u+v+2) (u+v+W n u v+3) z}

private theorem rowsEquiv (n : ℕ) : Nonempty
    (OpenRows (n+6) ≃ ((u : U n) × (v : V n u.val) × FiberAt n u.val v.val)) := by
  let forward (x : OpenRows (n+6)) :
      (u : U n) × (v : V n u.val) × FiberAt n u.val v.val := by
    have hx := x.property.1
    have hs := x.property.2
    simp only [strict] at hx
    let u : U n := ⟨x.val 0-1, by omega⟩
    let v : V n u.val := ⟨x.val 1-x.val 0-1, by simp [u]; omega⟩
    refine ⟨u,v,⟨(x.val 3,x.val 4,x.val 5), ?_⟩⟩
    unfold admissible
    simp [u,v,W]
    omega
  let backward (p : (u : U n) × (v : V n u.val) × FiberAt n u.val v.val) :
      OpenRows (n+6) := by
    rcases p with ⟨u,v,z⟩
    have hz := z.property
    simp only [admissible] at hz
    refine ⟨![u.val+1,u.val+v.val+2,u.val+v.val+W n u.val v.val+3,z.val.1,z.val.2.1,z.val.2.2], ?_⟩
    simp [strict, W] at *
    omega
  refine ⟨⟨forward,backward,?_,?_⟩⟩
  · rintro ⟨x,hx,hs⟩
    simp only [strict] at hx
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [forward,backward,W] <;> omega
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩,z⟩
    simp [forward, backward, show u+v+1-u-1=v by omega]
    refine (Subtype.heq_iff_coe_eq (a2 := z) ?_).2 ?_
    · intro q
      dsimp [FiberAt]
      simp [W, show u+v+1-u-1=v by omega]
    · rfl

theorem rows_count (n : ℕ) :
    Nat.card (OpenRows (n+6)) =
    ∑ u : U n, ∑ v : V n u.val, weight u.val v.val (W n u.val v.val) := by
  obtain ⟨equiv⟩ := rowsEquiv n
  rw [Nat.card_congr equiv]
  have step (u : U n) (v : V n u.val) : Nat.card (FiberAt n u.val v.val) =
      weight u.val v.val (W n u.val v.val) := by
    exact fiber_count (by omega) (by omega)
  have (u : U n) (v : V n u.val) : Finite (FiberAt n u.val v.val) := by
    apply Finite.of_injective (fun z : FiberAt n u.val v.val =>
      ((⟨z.val.1, show z.val.1 < n+10 by have hz := z.property; simp [admissible,W] at hz; omega⟩ : Fin (n+10)),
       (⟨z.val.2.1, show z.val.2.1 < n+10 by have hz := z.property; simp [admissible,W] at hz; omega⟩ : Fin (n+10)),
       (⟨z.val.2.2, show z.val.2.2 < n+10 by have hz := z.property; simp [admissible,W] at hz; omega⟩ : Fin (n+10))))
    rintro ⟨⟨i,j,k⟩,hi⟩ ⟨⟨i',j',k'⟩,hi'⟩
    simp [Fin.ext_iff]
  simp [Nat.card_sigma, step]
end JovovicOpen

namespace JovovicOpen

open PowerSeries
abbrev Series := PowerSeries ℤ
def rise (i n : ℕ) : ℤ := (i+n).choose i
noncomputable def seriesOf (d : ℕ) (hd : d ≠ 0) (i : ℕ) : Series :=
  expand d hd (mk (rise i))

theorem seriesOf_rule (d : ℕ) (hd : d ≠ 0) (i : ℕ) :
    seriesOf d hd i * (1-X^d)^(i+1) = 1 := by
  unfold seriesOf rise
  simpa [expand_X] using
    congrArg (expand d hd) (mk_add_choose_mul_one_sub_pow_eq_one ℤ i)

theorem coeff_stride (d : ℕ) (hd : d ≠ 0) (f g : Series) (n : ℕ) :
    coeff n (expand d hd f * g) =
    ∑ j : Fin (n/d+1), coeff j.val f * coeff (n-d*j.val) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff j f * coeff (n-d*j) g)]
  simp_rw [coeff_expand, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun a _ => a/d) (fun b _ => d*b)
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact fun a h => Nat.div_le_div_right h.1
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    intro b hb
    exact ⟨by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mp hb,
      dvd_mul_right _ _⟩
  · intro a ha
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
  · intro b hb
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)
  · intro a ha
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]

noncomputable def term (i j k : ℕ) : Series :=
  seriesOf 3 (by decide) i * (seriesOf 2 (by decide) j * mk (rise k))

theorem term_coeff (i j k n : ℕ) : coeff n (term i j k) =
    ∑ u : Fin (n/3+1), ∑ v : Fin ((n-3*u.val)/2+1),
      rise i u.val * rise j v.val * rise k (n-3*u.val-2*v.val) := by
  unfold term seriesOf
  rw [coeff_stride]
  simp_rw [coeff_mk, coeff_stride, coeff_mk, Finset.mul_sum, mul_assoc]
end JovovicOpen

namespace JovovicOpen

def formalWeight (u v w : ℕ) : ℤ :=
      (-1) * (rise 0 u * rise 0 v * rise 0 w) +
      (1) * (rise 0 u * rise 0 v * rise 1 w) +
      (4) * (rise 0 u * rise 1 v * rise 0 w) +
      (-2) * (rise 0 u * rise 1 v * rise 1 w) +
      (-5) * (rise 0 u * rise 2 v * rise 0 w) +
      (1) * (rise 0 u * rise 2 v * rise 1 w) +
      (2) * (rise 0 u * rise 3 v * rise 0 w) +
      (10) * (rise 1 u * rise 0 v * rise 0 w) +
      (-5) * (rise 1 u * rise 0 v * rise 1 w) +
      (-12) * (rise 1 u * rise 1 v * rise 0 w) +
      (2) * (rise 1 u * rise 1 v * rise 1 w) +
      (4) * (rise 1 u * rise 2 v * rise 0 w) +
      (-21) * (rise 2 u * rise 0 v * rise 0 w) +
      (4) * (rise 2 u * rise 0 v * rise 1 w) +
      (8) * (rise 2 u * rise 1 v * rise 0 w) +
      (12) * (rise 3 u * rise 0 v * rise 0 w)
private theorem rect_q (u v : ℕ) (h : u≤v) :
    (rectangles u v : ℚ) = (u:ℚ)*(u+1)*(3*(v:ℚ)+1-u)/6 := by
  have z : (6:ℚ)*rectangles u v + u*((u:ℚ)+1)*u = u*((u:ℚ)+1)*(3*(v:ℚ)+1) := by
    exact_mod_cast rectangles_cubic u v h
  linarith only [z]

private lemma choose2 (n : ℕ) : ((rise 2 n : ℤ) : ℚ) = ((n:ℚ)+1)*(n+2)/2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n+2) 2
  norm_num [Nat.descFactorial_succ] at h
  rw [rise, Nat.add_comm 2 n]
  push_cast
  have hh : (2:ℚ)*((n+2).choose 2:ℕ) = ((n:ℚ)+1)*(n+2) := by
    exact_mod_cast (show 2*(n+2).choose 2 = (n+1)*(n+2) by nlinarith only [h])
  linarith

private lemma choose3 (n : ℕ) : ((rise 3 n : ℤ) : ℚ) = ((n:ℚ)+1)*(n+2)*(n+3)/6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n+3) 3
  norm_num [Nat.descFactorial_succ] at h
  rw [show n+3-2=n+1 by omega] at h
  have hh : (6:ℚ)*((n+3).choose 3:ℕ) = ((n:ℚ)+1)*(n+2)*(n+3) := by
    exact_mod_cast (show 6*(n+3).choose 3 = (n+1)*(n+2)*(n+3) by nlinarith only [h])
  rw [rise, Nat.add_comm 3 n]
  push_cast
  linarith

theorem weight_formula (u v w : ℕ) : (weight u v w : ℤ) = formalWeight u v w := by
  apply (Int.cast_inj (α := ℚ)).mp
  unfold formalWeight weight
  push_cast
  simp only [choose2, choose3]
  rw [rect_q u (u+v+1) (by omega), rect_q u (u+v+w+2) (by omega),
    rect_q (u+v+1) (u+v+w+2) (by omega)]
  simp [rise]
  ring
end JovovicOpen

namespace JovovicOpen
open PowerSeries

noncomputable def total : Series :=
  C (-1 : ℤ) * term 0 0 0 +
  C (1 : ℤ) * term 0 0 1 +
  C (4 : ℤ) * term 0 1 0 +
  C (-2 : ℤ) * term 0 1 1 +
  C (-5 : ℤ) * term 0 2 0 +
  C (1 : ℤ) * term 0 2 1 +
  C (2 : ℤ) * term 0 3 0 +
  C (10 : ℤ) * term 1 0 0 +
  C (-5 : ℤ) * term 1 0 1 +
  C (-12 : ℤ) * term 1 1 0 +
  C (2 : ℤ) * term 1 1 1 +
  C (4 : ℤ) * term 1 2 0 +
  C (-21 : ℤ) * term 2 0 0 +
  C (4 : ℤ) * term 2 0 1 +
  C (8 : ℤ) * term 2 1 0 +
  C (12 : ℤ) * term 3 0 0

private theorem total_coeff (n : ℕ) :
    coeff n total = ∑ u : U n, ∑ v : V n u.val, (weight u.val v.val (W n u.val v.val) : ℤ) := by
  simp only [total, map_add, coeff_C_mul, term_coeff, W, weight_formula, formalWeight,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem rows_series :
    (mk fun n : ℕ => (Nat.card (OpenRows n) : ℤ)) = X^6 * total := by
  ext n
  rw [coeff_mk, coeff_X_pow_mul']
  by_cases hn : 6 ≤ n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [if_pos (by omega), show 6+k-6=k by omega, show 6+k=k+6 by omega, rows_count, total_coeff]
    push_cast
    rfl
  · rw [if_neg hn]
    have : IsEmpty (OpenRows n) := ⟨fun x => by
      have h := x.property
      simp only [strict] at h
      omega⟩
    simp

private theorem term_rule (i j k : ℕ) :
    term i j k * ((1-X^3)^(i+1) * ((1-X^2)^(j+1)*(1-X)^(k+1))) = 1 := by
  unfold term
  calc
    _ = (seriesOf 3 (by decide) i * (1-X^3)^(i+1)) *
        ((seriesOf 2 (by decide) j * (1-X^2)^(j+1)) *
        (mk (rise k) * (1-X)^(k+1))) := by ac_rfl
    _ = 1 := by
      rw [seriesOf_rule, seriesOf_rule]
      change 1*(1*((mk (fun n : ℕ => ((k+n).choose k : ℤ))) * (1-X)^(k+1)))=1
      rw [mk_add_choose_mul_one_sub_pow_eq_one]
      simp

private noncomputable def denom : Series := (1-X)^6*(1+X)^4*(1+X+X^2)^4
private theorem shrink (i j k : ℕ) (t : Series)
    (eq : denom = ((1-X^3)^(i+1) * ((1-X^2)^(j+1)*(1-X)^(k+1)))*t) :
    term i j k * denom = t := by
  rw [eq, ← mul_assoc, term_rule, one_mul]

theorem open_chamber :
    (mk fun n : ℕ => (Nat.card (OpenRows n) : ℤ)) *
      ((1-X)^6*(1+X)^4*(1+X+X^2)^4) = X^6 *
      (2 + 7*X + 16*X^2 + 40*X^3 + 81*X^4 + 104*X^5 + 100*X^6 + 85*X^7 +
        60*X^8 + 29*X^9 + 11*X^10 + 4*X^11 + X^12) := by
  rw [rows_series, mul_assoc]
  apply congrArg (fun f : Series => X^6 * f)
  change total * denom = _
  simp only [total, add_mul, mul_assoc]
  rw [shrink 0 0 0 ((1-X)^3*(1+X)^3*(1+X+X^2)^3) (by unfold denom; ring)]
  rw [shrink 0 0 1 ((1-X)^2*(1+X)^3*(1+X+X^2)^3) (by unfold denom; ring)]
  rw [shrink 0 1 0 ((1-X)^2*(1+X)^2*(1+X+X^2)^3) (by unfold denom; ring)]
  rw [shrink 0 1 1 ((1-X)^1*(1+X)^2*(1+X+X^2)^3) (by unfold denom; ring)]
  rw [shrink 0 2 0 ((1-X)^1*(1+X)^1*(1+X+X^2)^3) (by unfold denom; ring)]
  rw [shrink 0 2 1 ((1-X)^0*(1+X)^1*(1+X+X^2)^3) (by unfold denom; ring)]
  rw [shrink 0 3 0 ((1-X)^0*(1+X)^0*(1+X+X^2)^3) (by unfold denom; ring)]
  rw [shrink 1 0 0 ((1-X)^2*(1+X)^3*(1+X+X^2)^2) (by unfold denom; ring)]
  rw [shrink 1 0 1 ((1-X)^1*(1+X)^3*(1+X+X^2)^2) (by unfold denom; ring)]
  rw [shrink 1 1 0 ((1-X)^1*(1+X)^2*(1+X+X^2)^2) (by unfold denom; ring)]
  rw [shrink 1 1 1 ((1-X)^0*(1+X)^2*(1+X+X^2)^2) (by unfold denom; ring)]
  rw [shrink 1 2 0 ((1-X)^0*(1+X)^1*(1+X+X^2)^2) (by unfold denom; ring)]
  rw [shrink 2 0 0 ((1-X)^1*(1+X)^3*(1+X+X^2)^1) (by unfold denom; ring)]
  rw [shrink 2 0 1 ((1-X)^0*(1+X)^3*(1+X+X^2)^1) (by unfold denom; ring)]
  rw [shrink 2 1 0 ((1-X)^0*(1+X)^2*(1+X+X^2)^1) (by unfold denom; ring)]
  rw [shrink 3 0 0 ((1-X)^0*(1+X)^3*(1+X+X^2)^0) (by unfold denom; ring)]
  norm_num
  ring
end JovovicOpen

theorem JovovicOpen.boundary_suffices : OMA.R_oeis_a052281_R1.H2 →
    type_of% @OMA.S_oeis_a052281.main :=
  OMA.R_oeis_a052281_R1.main JovovicOpen.open_chamber
