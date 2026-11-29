import ChordCycle
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeChordCycle Equiv
namespace NanoconeEar
theorem cyclic {k} (p : Perm (Fin k)) (d : Fin k) : p.IsCycleOn (orbit p d) := by
  have mem u : u ∈ orbit p d ↔ p.SameCycle d u := by simp [orbit]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,p.injective.injOn,?_⟩,
    fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩
theorem sameOrb {k} (p : Perm (Fin k)) {d e} (h : p.SameCycle d e) : orbit p d=orbit p e := by
  ext i;simp only [orbit,Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨h.symm.trans,h.trans⟩
theorem vturn (M : MapData) (d) : vertex M (M.turn d)=vertex M d := Subtype.ext (sameOrb _ Perm.SameCycle.rfl.apply_left)
theorem fturn {M w} (hp : IsPatch w M) (d) : incidentFace M (M.turn d)=incidentFace M (M.flip d) := by
  have H : face M (M.flip d)=M.turn d := by simp [face,Perm.mul_apply,(hp.1 _).1]
  rw [←H];exact Subtype.ext (sameOrb _ Perm.SameCycle.rfl.apply_left)
theorem not_outer {M w} (hp : IsPatch w M) {a} (ha : a∈outside M) : M.turn a ∉ outside M := by
  intro bad
  have eqn := hp.2.2.2.2.2.2.2.1 a (M.turn a) ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp bad).2) Perm.SameCycle.rfl.apply_right
  have mem : a∈orbit M.turn a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have dd := ((cyclic M.turn a).pow_apply_eq mem (n:=1)).1 (by simpa using eqn.symm)
  change degree M a ∣ 1 at dd
  rcases hp.2.2.2.2.2.2.2.2.1 a with dg|⟨dg,_⟩ <;> rw [dg] at dd <;> norm_num at dd
theorem sameEdge {M w} (hp : IsPatch w M) {a b} (h : edgeOf hp a=edgeOf hp b) : a=b ∨ a=M.flip b := by
  have H := congrArg Subtype.val h
  dsimp [edgeOf] at H
  split_ifs at H <;> simp only at H
  · exact Or.inl H
  · exact Or.inr H
  · exact Or.inr (by rw [←H,(hp.1 a).1])
  · exact Or.inl (M.flip.injective H)

def arcEdge {M w} (hp : IsPatch w M) (a : Fin M.size) (k : ℕ) (x : Fin M.size) : Prop :=
  edgeOf hp x=edgeOf hp (M.turn ((face M^k) a)) ∨ ∃i<k, edgeOf hp x=edgeOf hp ((face M^i) a)

/-- The exterior face is assigned zero. The faces across the short boundary
interval are assigned one and all other exterior neighbors zero. The only
interfaces in the physical map are the specified boundary arc and chord. -/
theorem colors {M w} (hp : IsPatch w M) {a} (ha : a∈outside M) {k : ℕ}
    (hk : 0<k) (kl : k<(outside M).card) (c1 : M.flip (M.turn a)=M.turn ((face M^k) a)) :
    ∃ f : Face M → Bit, f (incidentFace M a)=0 ∧
    (∀ i<(outside M).card, f (incidentFace M (M.flip ((face M^i) a)))=if i<k then 1 else 0) ∧
    ∀ x, f (incidentFace M x)≠f (incidentFace M (M.flip x)) ↔ arcEdge hp a k x := by
  classical
  let u (i : ℕ) := (face M^i) a
  have out i : u i∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.pow_right⟩
  have inj {i t} (ih : i<(outside M).card) (th : t<(outside M).card) (eqn : u i=u t) : i=t :=
    (((cyclic _ _).pow_apply_eq_pow_apply ha).1 eqn).eq_of_lt_of_lt ih th
  have up i : u (i+1)=face M (u i) := by simp [u,pow_succ',Perm.mul_apply]
  let d (i : ℕ) := if i<k then u i else if i=k then M.turn (u k) else a
  have back : M.flip (M.turn (u k))=M.turn a := by rw [←c1,(hp.1 _).1]
  have walk (i) (hi : i<k+1) : vertex M (M.flip (d i))=vertex M (d (i+1)) := by
    rcases lt_or_eq_of_le (by omega : i≤k) with lt|rfl
    · by_cases next : i+1<k
      · simp only [d,if_pos lt,if_pos next,up,face,Perm.mul_apply,vturn]
      · have eqn : i+1=k := by omega
        have di : d i=u i := by simp [d,lt]
        have dk : d (i+1)=M.turn (u k) := by simp [d,eqn]
        rw [di,dk,vturn,←eqn,up];exact (vturn _ _).symm
    · simp [d,back,vturn]
  have close : vertex M (d (k+1))=vertex M (d 0) := by simp [d,show 0<k by omega,u]
  obtain ⟨f,shade⟩ := walk_coloring hp d (k+1) walk close
  have head (i) : incidentFace M (u i)=incidentFace M a := Subtype.ext (sameOrb _ Perm.SameCycle.rfl.pow_left)
  have nodup {i t} (ih : i<(outside M).card) (th : t<(outside M).card) :
      edgeOf hp (u i)=edgeOf hp (u t) ↔ i=t := by
    refine ⟨fun eqn => ?_,fun eqn => eqn ▸ rfl⟩
    rcases sameEdge hp eqn with s|s
    · exact inj ih th s
    · exact False.elim (NanoconeRotation.flip_not_outside hp (out t) (s ▸ out i))
  have radial {p q} (con : M.flip (M.turn (u p))=M.turn (u q)) (i) :
      edgeOf hp (u i)≠edgeOf hp (M.turn (u p)) := by
    intro eqn
    rcases sameEdge hp eqn with E|E
    · exact not_outer hp (out p) (E ▸ out i)
    · rw [con] at E;exact not_outer hp (out q) (E ▸ out i)
  have b0 : M.flip (M.turn (u k))=M.turn (u 0) := by simpa [u] using back
  have rim_mark (i) (hi : i<(outside M).card) : crosses hp d (k+1) (edgeOf hp (u i)) = if i<k then 1 else 0 := by
    simp only [crosses,Finset.sum_range_succ,d,lt_irrefl,radial b0 i,↓reduceIte,add_zero]
    change (∑ t∈Finset.range k, (if edgeOf hp (u i) = edgeOf hp (if t<k then u t else if t=k then M.turn (u k) else a) then 1 else 0 : Bit)) = _
    calc
      _ = ∑t∈Finset.range k, (if t=i then 1 else 0 : Bit) := by
        apply Finset.sum_congr rfl;intro t ht;have ht' := Finset.mem_range.mp ht
        simp only [if_pos ht',nodup hi (by omega : t<(outside M).card)]
        by_cases z : i=t <;> simp [z,eq_comm]
      _ = _ := by simp
  let g (F : Face M) := f (incidentFace M a)-f F
  refine ⟨g,sub_self _,fun i hi => ?_,fun x => ?_⟩
  · exact (congrArg (fun v => v-f (incidentFace M (M.flip (u i)))) (congrArg f (head i).symm)).trans ((shade (u i)).trans (rim_mark i hi))
  · have norm : g (incidentFace M x) ≠ g (incidentFace M (M.flip x)) ↔ crosses hp d (k+1) (edgeOf hp x)≠0 := by
      dsimp [g]; rw [←shade]; simp only [sub_right_inj,sub_eq_zero]
    rw [norm]
    have total : crosses hp d (k+1) (edgeOf hp x) =
        (∑ t∈Finset.range k, (if edgeOf hp x=edgeOf hp (u t) then 1 else 0 : Bit)) +
        (if edgeOf hp x=edgeOf hp (M.turn (u k)) then 1 else 0) := by
      rw [crosses,Finset.sum_range_succ];congr 1
      · apply Finset.sum_congr rfl;intro t ht;simp [d,Finset.mem_range.mp ht]
      · simp [d]
    rw [total]
    by_cases h : ∃t<k,edgeOf hp x=edgeOf hp (u t)
    · obtain ⟨s,hs,es⟩ := h
      have eall t (ht : t<k) : edgeOf hp x=edgeOf hp (u t) ↔ s=t := by rw [es];exact nodup (by omega) (by omega)
      have one : (∑ t∈Finset.range k, (if edgeOf hp x=edgeOf hp (u t) then 1 else 0 : Bit))=1 := by
        calc
          _ = ∑t∈Finset.range k, (if s=t then 1 else 0 : Bit) := by
            apply Finset.sum_congr rfl;intro t ht;simp only [eall t (Finset.mem_range.mp ht)]
          _ = 1 := by simp [hs]
      rw [one,if_neg (fun eqn => radial b0 s (es.symm.trans eqn)),add_zero]
      exact iff_of_true one_ne_zero (Or.inr ⟨s,hs,es⟩)
    · have sum0 : (∑ t∈Finset.range k, (if edgeOf hp x=edgeOf hp (u t) then 1 else 0 : Bit))=0 := by
        apply Finset.sum_eq_zero;intro t ht;exact if_neg (fun e => h ⟨t,Finset.mem_range.mp ht,e⟩)
      rw [sum0,zero_add]
      by_cases e : edgeOf hp x=edgeOf hp (M.turn (u k))
      · exact iff_of_true (by simp [e]) (Or.inl e)
      · exact iff_of_false (by simp [e]) (fun H => H.elim e h)
end NanoconeEar
#print axioms NanoconeEar.colors
