import Mathlib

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
