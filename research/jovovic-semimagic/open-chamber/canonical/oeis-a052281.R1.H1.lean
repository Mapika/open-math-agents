import OMAReductions.R_oeis_a052281_R1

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

theorem OMA.solution : OMA.R_oeis_a052281_R1.H1 := JovovicOpen.open_chamber
