import RimPhases
/-! STATUS: PARTIAL. Identify an actual position of a rim pentagon from a
cubic vertex of the nanocone exterior, following the signed rim-strip enumeration. -/
namespace NanoconeRimStarts
open OMA.S_oeis_a197988 NanoconeRotation Equiv
private def sep (a b : ℕ) := a≠3 ∨ b≠3

private theorem side_chain (n : ℕ) : (side n).IsChain sep := by
  induction n with
  | zero => simp [side]
  | succ n ih =>
    have eqn : side (n+1) = side n ++ [2,3] := by simp [side,List.replicate_succ']
    rw [eqn,List.isChain_append]
    simp [ih,List.isChain_cons_cons,sep]

private theorem boundary_chain (n : ℕ) : (boundary n ++ boundary n).IsChain sep := by
  have good (s : List ℕ) : (s ++ side n).IsChain sep ↔ s.IsChain sep := by
    simp [List.isChain_append,side_chain,show (side n).head?=some 2 by rfl,sep]
  simp only [boundary,←List.append_assoc,good,side_chain]

private theorem orbit_cycle {k} (p : Perm (Fin k)) (d : Fin k) : p.IsCycleOn (orbit p d) := by
  have mem u : u ∈ orbit p d ↔ p.SameCycle d u := by simp [orbit]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,p.injective.injOn,?_⟩,
    fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩

theorem next_is_two {M : MapData} {n} (hp : IsPatch (boundary n) M) {d} (hd : d∈outside M)
    (deg : degree M d=3) : degree M (face M d)=2 := by
  obtain ⟨a,ha,word⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2
  let w := boundaryWord M a
  have ch : (w++w).IsChain sep := by
    rcases word with e|e
    · simpa [w,e] using boundary_chain n
    · change (boundaryWord M a ++ boundaryWord M a).IsChain sep
      rw [e,←List.reverse_append,List.isChain_reverse]
      exact (boundary_chain n).imp fun x y H => Or.symm H
  let L := (outside M).card
  have len : w.length=L := by simp [w,boundaryWord,L]
  have cy : (face M).IsCycleOn (outside M) := orbit_cycle _ _
  obtain ⟨j,hj,hpos⟩ := cy.exists_pow_eq ha hd
  have hlen : j < w.length := len ▸ hj
  have rel := List.isChain_iff_getElem.mp ch j (by simp; omega)
  rw [List.getElem_append_left hlen] at rel
  have get (i : ℕ) (hi:i<w.length) : w[i] = degree M (((face M)^i) a) := by simp [w,boundaryWord]
  have one : (face M^(j+1)) a = face M d := by rw [pow_succ',Perm.mul_apply,hpos]
  have next : (w++w)[j+1]'(by simp; omega) = degree M (face M d) := by
    by_cases h : j+1<w.length
    · rw [List.getElem_append_left h,get,one]
    · rw [List.getElem_append_right (by omega),get]
      have H : j+1=w.length := by omega
      have closes : (face M ^ (j+1)) a = a := by rw [H,len]; exact cy.pow_card_apply ha
      simp [H,closes.symm.trans one]
  rw [get,hpos,deg,next] at rel
  exact (hp.2.2.2.2.2.2.2.2.1 (face M d)).resolve_left (by simpa [sep] using rel) |>.1

def starts (M : MapData) (F : Finset (Fin M.size)) (d : Fin M.size) : Prop :=
  d ∈ outside M ∧ degree M d = 3 ∧ M.flip d ∈ F

private theorem face_closed {M : MapData} {F} (hF : F ∈ orbits (face M)) {x y} (hx : x∈F)
    (xy : (face M).SameCycle x y) : y∈F := by
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hF
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.trans xy⟩

private theorem two_turns {M : MapData} {d} (deg : degree M d=2) : M.turn (M.turn d)=d := by
  have cyc := orbit_cycle M.turn d
  have mem : d∈orbit M.turn d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have H := cyc.pow_card_apply mem
  change (M.turn^degree M d) d=d at H
  rw [deg] at H
  exact H

private theorem two_link {M : MapData} {w} (hp : IsPatch w M) (d) (deg : degree M (face M d)=2) :
    (face M).SameCycle (M.flip d) (M.flip (face M d)) := by
  have H := two_turns deg
  change M.turn (M.turn (M.turn (M.flip d))) = M.turn (M.flip d) at H
  have equal := M.turn.injective H
  have step : face M (M.flip (face M d))=M.flip d := by
    simp [face,Perm.mul_apply,(hp.1 _).1,equal]
  rw [←step]
  exact Perm.SameCycle.rfl.apply_left

private theorem radial {M : MapData} {w} (hp : IsPatch w M) {d} (hd : d∈outside M)
    (deg : degree M d=3) : M.flip (M.turn d) ∉ outside M := by
  intro bad
  have H := (Finset.mem_filter.mp bad).2.apply_right
  have step : face M (M.flip (M.turn d))=M.turn (M.turn d) := by simp [face,Perm.mul_apply,(hp.1 _).1]
  rw [step] at H
  have f := hp.2.2.2.2.2.2.2.1 d (M.turn (M.turn d)) ((Finset.mem_filter.mp hd).2.symm.trans H)
    Perm.SameCycle.rfl.apply_right.apply_right
  have cyc := orbit_cycle M.turn d
  have mem : d∈orbit M.turn d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  have dd := (cyc.pow_apply_eq mem (n:=2)).1 (show (M.turn^2) d=d from f.symm)
  change degree M d ∣ 2 at dd
  rw [deg] at dd
  norm_num at dd

def marks (M : MapData) (d : Fin M.size) : Fin 3 → Fin M.size
  | 0 => M.flip d
  | 1 => M.flip (face M d)
  | 2 => M.turn d

private theorem mark_mem {M : MapData} {n} (hp : IsPatch (boundary n) M)
    {F} (hF : F ∈ orbits (face M)) {d} (hd : starts M F d) (i) : marks M d i ∈ F := by
  fin_cases i
  · exact hd.2.2
  · exact face_closed hF hd.2.2 (two_link hp d (next_is_two hp hd.1 hd.2.1))
  · apply face_closed hF hd.2.2
    change (face M).SameCycle (M.flip d) (M.turn d)
    have step : face M (M.flip d) = M.turn d := by simp [face,Perm.mul_apply,(hp.1 _).1]
    exact step ▸ Perm.SameCycle.rfl.apply_right

private noncomputable def readMark (M : MapData) (x : Fin M.size) : Fin M.size × Fin 3 := by
  classical
  exact if M.flip x∈outside M then
    if degree M (M.flip x)=3 then (M.flip x,0) else ((face M).symm (M.flip x),1)
  else (M.turn.symm x,2)

private theorem recovers {M : MapData} {n} (hp : IsPatch (boundary n) M)
    {F d} (hd : starts M F d) (i) : readMark M (marks M d i) = (d,i) := by
  have inn : face M d∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd.1).2.apply_right⟩
  fin_cases i
  · simp [marks,readMark,(hp.1 _).1,hd.1,hd.2.1]
  · simp [marks,readMark,(hp.1 _).1,inn,next_is_two hp hd.1 hd.2.1]
  · simp [marks,readMark,radial hp hd.1 hd.2.1]

theorem at_most_one {M : MapData} {n} (hp : IsPatch (boundary n) M)
    {F} (hf : F ∈ pentagons M) : Set.Subsingleton {d | starts M F d} := by
  classical
  let S := Finset.univ.filter (starts M F)
  have embed : Set.InjOn (fun p : Fin M.size × Fin 3 => marks M p.1 p.2) ((S ×ˢ Finset.univ : Finset (Fin M.size × Fin 3)) : Set _) := by
    intro p hp' q hq eqn
    have H (p : Fin M.size × Fin 3) (P : p ∈ S ×ˢ (Finset.univ : Finset (Fin 3))) :
        readMark M (marks M p.1 p.2)=p := recovers hp (Finset.mem_filter.mp (Finset.mem_product.mp P).1).2 p.2
    exact (H p hp').symm.trans ((congrArg (readMark M) eqn).trans (H q hq))
  have hs := Finset.card_le_card_of_injOn (fun p : Fin M.size × Fin 3 => marks M p.1 p.2)
    (s:=S ×ˢ Finset.univ) (t:=F) (fun p h => mark_mem hp
      (Finset.mem_erase.mp (Finset.mem_filter.mp hf).1).2 (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2 p.2) embed
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin,(Finset.mem_filter.mp hf).2] at hs
  have few : S.card≤1 := by omega
  intro x hx y hy
  exact (Finset.card_le_one.mp few) x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)

theorem unique_rim_start {M : MapData} {n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    {F} (hf : F∈pentagons M) (hits : rim M F) : ∃! d, starts M F d := by
  classical
  have hface := (Finset.mem_erase.mp (Finset.mem_filter.mp hf).1).2
  suffices exists_start : ∃ d, starts M F d by
    obtain ⟨d,hd⟩ := exists_start
    exact ⟨d,hd,fun y hy => at_most_one hp hf hy hd⟩
  by_contra! none
  let p := face M
  have back {d} (hd : d∈outside M) (hin : M.flip d∈F) : M.flip (p.symm d)∈F := by
    have two : degree M d=2 := ((hp.2.2.2.2.2.2.2.2.1 d).resolve_left (fun deg => none d ⟨hd,deg,hin⟩)).1
    have G := two_link hp (p.symm d) (by simpa [p] using two)
    simp only [show face M (p.symm d) = d from p.apply_symm_apply d] at G
    exact face_closed hface hin G.symm
  obtain ⟨d,hd,hin⟩ := hits
  have pred (j : ℕ) : (p⁻¹^j) d∈outside M ∧ M.flip ((p⁻¹^j) d)∈F := by
    induction j with
    | zero => simpa using And.intro hd hin
    | succ j ih =>
      rw [pow_succ',Perm.mul_apply]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ih.1).2.symm_apply_right⟩,
        back ih.1 ih.2⟩
  have sub : (outside M).image M.flip ⊆ F := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have cyc : p⁻¹.SameCycle d u := ((Finset.mem_filter.mp hd).2.symm.trans (Finset.mem_filter.mp hu).2).inv
    obtain ⟨j,eqn⟩ := cyc.exists_nat_pow_eq
    exact eqn ▸ (pred j).2
  have small := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ M.flip.injective,outside_length hp,(Finset.mem_filter.mp hf).2] at small
  omega


def cubic (M : MapData) := (outside M).filter (fun d => degree M d=3)

private theorem word_count (n) : (boundary n).count 3=3*n := by
  have C (m : ℕ) : ((List.replicate m ([2,3]:List ℕ)).flatten).count 3=m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,ih]
  simp [boundary,side,C]
  omega

theorem cubic_count {M : MapData} {n} (hp : IsPatch (boundary n) M) :
    (cubic M).card = 3*n := by
  classical
  obtain ⟨a,ha,word⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2
  let L := (outside M).card
  let v (j : ℕ) := (face M^j) a
  let S := (Finset.range L).filter fun j => degree M (v j)=3
  have cyc : (face M).IsCycleOn (outside M) := orbit_cycle _ _
  have bij : S.card = (cubic M).card := by
    apply Finset.card_bij (fun j _ => v j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.pow_right⟩,
        (Finset.mem_filter.mp hj).2⟩
    · intro i hi j hj eqn
      exact ((cyc.pow_apply_eq_pow_apply ha).1 eqn).eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    · intro y hy
      obtain ⟨j,hj,eqn⟩ := cyc.exists_pow_eq ha (Finset.mem_filter.mp hy).1
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,(congrArg (degree M) eqn).trans (Finset.mem_filter.mp hy).2⟩,eqn⟩
  have listcount : (boundaryWord M a).count 3 = S.card := by
    let pred (j : ℕ) := degree M (v j) == 3
    have eqf : ((List.range L).filter pred).toFinset = S := by ext j; simp [S,pred]
    rw [←eqf,List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    simp [boundaryWord,List.count_eq_length_filter,List.filter_map,pred,L,v,Function.comp_def]
  rcases word with e|e <;> simpa [e,word_count] using bij.symm.trans listcount.symm

private theorem degree_invariant {M : MapData} {h : Perm (Fin M.size)} (ct : Commute h M.turn) (d) :
    degree M (h d)=degree M d := by
  unfold degree
  have eqn : (orbit M.turn d).image h = orbit M.turn (h d) := by
    ext y
    simp only [orbit,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(DFunLike.congr_fun (ct.zpow_right i).eq d).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(M.turn^i) d,⟨i,rfl⟩,DFunLike.congr_fun (ct.zpow_right i).eq d⟩
  rw [←eqn,Finset.card_image_of_injective _ h.injective]

private theorem carry {M : MapData} {h : Perm (Fin M.size)} (cf : Commute h M.flip)
    (ct : Commute h M.turn) (co : (outside M).image h=outside M) {F d}
    (hd : starts M F d) : starts M (F.image h) (h d) := by
  refine ⟨co ▸ Finset.mem_image_of_mem h hd.1,(degree_invariant ct d).trans hd.2.1,?_⟩
  exact (DFunLike.congr_fun cf.eq d) ▸ Finset.mem_image_of_mem h hd.2.2

open Classical in
theorem quotient_phase {M : MapData} {n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    {h : Perm (Fin M.size)} (cf : Commute h M.flip) (ct : Commute h M.turn)
    (ord : h^3=1) (ne : h≠1) :
    ((cubic M).image (project h)).card = n ∧ ∃! q : DartOrbits h,
      ∃ F ∈ pentagons M, ∃ d, starts M F d ∧ project h d=q := by
  classical
  have co := preserves_outside hn hp cf ct
  have cinv : (cubic M).image h=cubic M := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨co ▸ Finset.mem_image_of_mem h a,(degree_invariant ct d).trans b⟩
    · rw [Finset.card_image_of_injective _ h.injective]
  have C := invariant_card hp cf ct ord ne cinv
  rw [cubic_count hp] at C
  refine ⟨by omega,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨u,hu,F,hF,h5,hit⟩,_⟩ := (show IsPatch (boundary n) M from hp)
  have pF : F∈pentagons M := Finset.mem_filter.mpr ⟨hF,h5⟩
  obtain ⟨d,hd,_⟩ := unique_rim_start hn hp pF ⟨u,hu,hit⟩
  refine ⟨project h d,⟨F,pF,d,hd,rfl⟩,?_⟩
  rintro _ ⟨G,hG,e,he,rfl⟩
  have E := single_pentagon_orbit hp cf ct co ord ne pF
  rw [E] at hG
  simp only [Finset.mem_insert,Finset.mem_singleton] at hG
  have H := carry cf ct co hd
  have K := carry cf ct co H
  have p1 := pentagon_image cf ct co pF
  have p2 := pentagon_image cf ct co p1
  rcases hG with rfl|rfl|rfl
  · exact congrArg (project h) (at_most_one hp pF he hd)
  · rw [at_most_one hp p1 he H]
    exact ((dart_fiber ord d _).2 (Or.inr (Or.inl rfl))).symm
  · rw [at_most_one hp p2 he K]
    exact ((dart_fiber ord d _).2 (Or.inr (Or.inr rfl))).symm

end NanoconeRimStarts
#print axioms NanoconeRimStarts.quotient_phase
