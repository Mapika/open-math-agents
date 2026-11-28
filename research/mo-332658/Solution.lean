import OMAStatements.S_mo_332658

/-!
# Every positive minimum size of a transitive dominating set occurs

Source: https://mathoverflow.net/questions/332658
Credit: @Mapika

Replace each vertex of a directed triangle by a copy of the previous
tournament. A transitive dominating set misses one block. The next block
must be dominated internally, and dominating the missing block needs
another vertex outside that next block. Conversely, one minimum set and
one more vertex in the following block attain this lower bound.
-/

namespace OMA.S_mo_332658

def cycle (i j : Fin 3) : Prop := (i.val+1)%3 = j.val

def liftRel {V : Type} (r : V → V → Prop) (x y : Fin 3 × V) : Prop :=
  (x.1 = y.1 ∧ r x.2 y.2) ∨ cycle x.1 y.1

end OMA.S_mo_332658

namespace OMA.S_mo_332658

private theorem noCycleSelf (i : Fin 3) : ¬ cycle i i := by
  revert i
  unfold cycle
  decide

theorem lift_is_tournament {V : Type} {r : V → V → Prop} (ht : IsTournament r) :
    IsTournament (liftRel r) := by
  constructor
  · rintro ⟨i,x⟩ h
    exact h.elim (fun h => ht.1 x h.2) (noCycleSelf i)
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases he : i = j
    · subst j
      have hxy : x ≠ y := by rintro rfl; exact h rfl
      simpa [liftRel, noCycleSelf] using ht.2 x y hxy
    · have cross : ∀ i j : Fin 3, i ≠ j → (cycle i j ↔ ¬ cycle j i) := by unfold cycle; decide
      simpa [liftRel, he, Ne.symm he] using cross i j he

private def firstCopy (V : Type) : V ↪ Fin 3 × V :=
  ⟨fun x => (0,x), fun _ _ h => congrArg Prod.snd h⟩

private theorem firstCopy_apply {V : Type} (a : V) : firstCopy V a = (0,a) := rfl

theorem lift_upper {V : Type} [Nonempty V] {r : V → V → Prop} {S : Finset V}
    (ht : IsTournament r) (hS : Good r S) :
    ∃ T : Finset (Fin 3 × V), Good (liftRel r) T ∧ T.card = S.card + 1 := by
  classical
  let v : V := Classical.choice ‹Nonempty V›
  let T := insert ((1 : Fin 3),v) (S.map (firstCopy V))
  have mem (x : Fin 3 × V) : x ∈ T ↔ x = (1,v) ∨ ∃ a ∈ S, x = (0,a) := by
    simp [T, firstCopy_apply, eq_comm]
  have hne : ((1 : Fin 3),v) ∉ S.map (firstCopy V) := by
    simp [firstCopy_apply]
  refine ⟨T, ⟨?_,?_⟩, by simp [T, hne]⟩
  · intro a ha b hb c hc hab hbc
    rcases (mem a).mp ha with rfl | ⟨a,haS,rfl⟩ <;>
      rcases (mem b).mp hb with rfl | ⟨b,hbS,rfl⟩ <;>
      rcases (mem c).mp hc with rfl | ⟨c,hcS,rfl⟩ <;>
      simp [liftRel,cycle,ht.1] at hab hbc ⊢
    exact hS.1 _ haS _ hbS _ hcS hab hbc
  · rintro ⟨i,x⟩ hout
    fin_cases i
    · have hx : x ∉ S := fun hx => hout ((mem _).mpr (.inr ⟨x,hx,rfl⟩))
      obtain ⟨a,ha,har⟩ := hS.2 x hx
      exact ⟨(0,a),(mem _).mpr (.inr ⟨a,ha,rfl⟩), Or.inl ⟨rfl,har⟩⟩
    · have hn : S.Nonempty := by
        by_contra! h
        have := hS.2 v (by simp [h])
        simp [h] at this
      obtain ⟨a,ha⟩ := hn
      exact ⟨(0,a),(mem _).mpr (.inr ⟨a,ha,rfl⟩), Or.inr (by rfl)⟩
    · exact ⟨(1,v),(mem _).mpr (.inl rfl), Or.inr (by rfl)⟩

end OMA.S_mo_332658

namespace OMA.S_mo_332658

private def successorBlock (i : Fin 3) : Fin 3 :=
  ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

private theorem missingBlock {V : Type} {r : V → V → Prop}
    {S : Finset (Fin 3 × V)} (hS : Good (liftRel r) S) :
    ∃ i : Fin 3, ∀ x : V, (i, x) ∉ S := by
  by_contra! h
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  obtain ⟨c, hc⟩ := h 2
  have hac := hS.1 _ ha _ hb _ hc (Or.inr (by unfold cycle; decide : cycle 0 1))
    (Or.inr (by unfold cycle; decide : cycle 1 2))
  exact hac.elim (fun hh => (by decide : (0 : Fin 3) ≠ 2) hh.1)
    (by unfold cycle; decide : ¬ cycle 0 2)

theorem lift_lower {V : Type} [Nonempty V] {r : V → V → Prop} {k : ℕ}
    (hlower : ∀ A : Finset V, Good r A → k ≤ A.card)
    (S : Finset (Fin 3 × V)) (hS : Good (liftRel r) S) : k + 1 ≤ S.card := by
  classical
  obtain ⟨i, hi⟩ := missingBlock hS
  let j := successorBlock i
  have incoming : ∀ t : Fin 3, cycle t j → t = i := by
    have h : ∀ a b : Fin 3, cycle b (successorBlock a) → b = a := by unfold cycle; decide
    exact h i
  have j_ne_i : j ≠ i := (by decide : ∀ a : Fin 3, successorBlock a ≠ a) i
  have no_back : ¬ cycle j i := (by unfold cycle; decide : ∀ a : Fin 3, ¬ cycle (successorBlock a) a) i
  let e : V ↪ Fin 3 × V := ⟨fun x => (j, x), fun _ _ h => congrArg Prod.snd h⟩
  let A := S.preimage e e.injective.injOn
  have memA (v : V) : v ∈ A ↔ (j, v) ∈ S := Finset.mem_preimage
  have hA : Good r A := by
    constructor
    · intro a ha b hb c hc hab hbc
      have hac := hS.1 (j, a) ((memA a).mp ha) (j, b) ((memA b).mp hb)
        (j, c) ((memA c).mp hc) (Or.inl ⟨rfl, hab⟩) (Or.inl ⟨rfl, hbc⟩)
      exact hac.elim (fun hed => hed.2) (fun hed => (j_ne_i (incoming j hed)).elim)
    · intro v hv
      obtain ⟨⟨t, x⟩, hx, hedge⟩ := hS.2 (j, v) (fun h => hv ((memA v).mpr h))
      rcases hedge with ⟨h, hrel⟩ | hcycle
      · change t = j at h
        subst t
        exact ⟨x, (memA x).mpr hx, hrel⟩
      · have ht := incoming t hcycle
        subst t
        exact (hi x hx).elim
  have hstrict : A.map e ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.map_subset_iff_subset_preimage.mpr (by rfl), ?_⟩
    intro heq
    let v : V := Classical.choice ‹Nonempty V›
    obtain ⟨p, hp, hpi⟩ := hS.2 (i, v) (hi v)
    rw [← heq] at hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hp
    exact hpi.elim (fun h => j_ne_i h.1) no_back
  have hc : A.card < S.card := by simpa using Finset.card_lt_card hstrict
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (hlower A hA) hc)

end OMA.S_mo_332658

namespace OMA.S_mo_332658

theorem ternary_realization (n : ℕ) :
    ∃ V : Type, Finite V ∧ Nonempty V ∧
      ∃ r : V → V → Prop, IsTournament r ∧ ExactSize r (n+1) := by
  induction n with
  | zero =>
    let r : Unit → Unit → Prop := fun _ _ => False
    refine ⟨Unit, inferInstance, inferInstance, r, ?_, ?_, ?_⟩
    · exact ⟨fun _ => id, fun a b hab => False.elim (hab (Subsingleton.elim a b))⟩
    · refine ⟨{()}, ⟨?_,?_⟩, by simp⟩
      · intro _ _ _ _ _ _ h; exact h.elim
      · intro v hv; cases v; simp at hv
    · intro S hS
      have hin : () ∈ S := by
        by_contra hout
        obtain ⟨a,_,h⟩ := hS.2 () hout
        exact h
      exact Finset.card_pos.mpr ⟨(),hin⟩
  | succ n ih =>
    obtain ⟨V,hfin,hn,r,ht,⟨S,hS,size⟩,lo⟩ := ih
    let := hfin
    let := hn
    obtain ⟨T,hT,hsize⟩ := lift_upper ht hS
    refine ⟨Fin 3 × V,inferInstance,inferInstance,liftRel r,lift_is_tournament ht,?_,?_⟩
    · exact ⟨T,hT,by omega⟩
    · exact lift_lower lo

end OMA.S_mo_332658

theorem OMA.solution : type_of% @OMA.S_mo_332658.main := by
  rintro (_|n) hn
  · omega
  · obtain ⟨V,fin,_,r,ht,hk⟩ := OMA.S_mo_332658.ternary_realization n
    exact ⟨V,fin,r,ht,hk⟩
