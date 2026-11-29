import OMAStatements.S_oeis_a197988

/-! STATUS: KNOWN. Incidence curvature for any selected set of interior faces.
The classical disk formula appears in Graver and Graves, Fullerene Patches I (2010).
No disk hypothesis is needed for the modulo-six identity. -/
namespace NanoconeCurvature
open OMA.S_oeis_a197988 Equiv Finset
variable {M : MapData}
abbrev Faces (M : MapData) := Finset (Finset (Fin M.size))
def darts (S : Faces M) := S.biUnion id
def level (S : Faces M) (v : Finset (Fin M.size)) := (v ∩ darts S).card
def countLevel (M : MapData) (S : Faces M) (k : ℕ) :=
  ((orbits M.turn).filter (fun v=>level S v=k)).card
def pent (S : Faces M) := (S.filter (fun F=>F.card=5)).card
private theorem orbit_cyc {k} (p : Perm (Fin k)) (d) : p.IsCycleOn (orbit p d) := by
  have mem u : u∈orbit p d ↔ p.SameCycle d u := by simp [orbit]
  refine ⟨⟨fun _ H => (mem _).2 ((mem _).1 H).apply_right,p.injective.injOn,?_⟩,
    fun _ A _ B => ((mem _).1 A).symm.trans ((mem _).1 B)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩

private theorem own {k} (p : Perm (Fin k)) (d) : d∈orbit p d := mem_filter.mpr ⟨mem_univ _,Perm.SameCycle.rfl⟩
private theorem member {k} (p : Perm (Fin k)) {F} (hF : F∈orbits p) (d) :
    d∈F ↔ orbit p d=F := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hF
  constructor
  · intro hd
    have t := (mem_filter.mp hd).2
    ext y
    simp only [orbit,mem_filter,mem_univ,true_and]
    exact ⟨t.trans,t.symm.trans⟩
  · intro h; rw [←h]; exact own _ _
theorem in_darts {S : Faces M} (hS : S⊆inside M) (d) :
    d∈darts S ↔ orbit (face M) d∈S := by
  constructor
  · intro h; obtain ⟨F,hF,hm⟩ := mem_biUnion.mp h
    rwa [(member _ (mem_erase.mp (hS hF)).2 _).1 hm]
  · intro h; exact mem_biUnion.mpr ⟨_,h,own _ _⟩

theorem not_outer {S : Faces M} (hS : S⊆inside M) {d} (h : d∈outside M) : d∉darts S := by
  intro H
  have O : outside M ∈ orbits (face M) := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  exact (mem_erase.mp (hS ((in_darts hS _).1 H))).1 ((member _ O _).1 h)

private theorem around {S : Faces M} (hS : S⊆inside M) {w} (hp : IsPatch w M) (d) :
    M.flip d∈darts S ↔ M.turn d∈darts S := by
  rw [in_darts hS,in_darts hS]
  have e : face M (M.flip d)=M.turn d := by simp [face,Perm.mul_apply,(hp.1 d).1]
  have O : orbit (face M) (M.flip d) ∈ orbits (face M) := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have H : M.turn d ∈ orbit (face M) (M.flip d) := by
    rw [←e];exact mem_filter.mpr ⟨mem_univ _,Perm.SameCycle.rfl.apply_right⟩
  rw [(member _ O _).1 H]

private theorem area {S : Faces M} (hS : S⊆inside M) {w} (hp : IsPatch w M) :
    (darts S).card + pent S = 6*S.card := by
  classical
  have dis : (↑S : Set (Finset (Fin M.size))).PairwiseDisjoint id := by
    intro F hF G hG ne
    apply Finset.disjoint_left.mpr
    intro d hd he
    exact ne (((member _ (mem_erase.mp (hS hF)).2 _).1 hd).symm.trans ((member _ (mem_erase.mp (hS hG)).2 _).1 he))
  rw [darts,card_biUnion dis,pent,card_filter,←sum_add_distrib]
  calc
    _ = ∑ _ ∈ S, 6 := by
      apply Finset.sum_congr rfl; intro F hf
      obtain h|h := hp.2.2.2.2.2.2.2.2.2.1 F (hS hf) <;> simp [h]
    _ = _ := by simp [Nat.mul_comm]
private theorem grouped {k} (p : Perm (Fin k)) (D : Finset (Fin k)) :
    D.card = ∑ V ∈ orbits p, (V ∩ D).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=orbit p) (t:=orbits p)
    (fun i _ => mem_image.mpr ⟨i,mem_univ _,rfl⟩ : Set.MapsTo (orbit p) D (orbits p))]
  apply Finset.sum_congr rfl;intro v hv;congr 1;ext i
  simp [member p hv i, and_comm]
private theorem level_le {S : Faces M} {w} (hp : IsPatch w M) {V} (hV : V∈orbits M.turn) :
    level S V ≤ 3 := by
  obtain ⟨d,_,rfl⟩ := mem_image.mp hV
  apply (card_le_card inter_subset_left).trans
  have H := hp.2.2.2.2.2.2.2.2.1 d
  change degree M d≤3;omega

private theorem count_level_sum {S : Faces M} {w} (hp : IsPatch w M) :
    (darts S).card=countLevel M S 1+2*countLevel M S 2+3*countLevel M S 3 := by
  classical
  rw [grouped M.turn]
  simp only [countLevel,card_filter,Finset.mul_sum,←sum_add_distrib]
  apply Finset.sum_congr rfl; intro V hV
  change level S V=_
  have h := level_le (S:=S) hp hV
  interval_cases H:level S V <;> simp

private def localPairs (S : Faces M) (V : Finset (Fin M.size)) :=
  ((V ∩ darts S).filter (fun d=> M.turn d∈darts S)).card

private theorem two_names {k} (p : Perm (Fin k)) (x) {V : Finset (Fin k)}
    (hx : V=orbit p x) (card : V.card=2) :
    x≠p x ∧ p (p x)=x ∧ V={x,p x} := by
  subst V
  have cyc := orbit_cyc p x
  have m := own p x
  have no : x≠p x := by
    intro h
    have H := (cyc.pow_apply_eq m (n:=1)).1 (by simpa using h.symm)
    rw [card] at H; norm_num at H
  have close := cyc.pow_card_apply m
  rw [card] at close
  refine ⟨no,close,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro a h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact m
    · exact mem_filter.mpr ⟨mem_univ _,Perm.SameCycle.rfl.apply_right⟩
  · simp [card,no]

private theorem three_names {k} (p : Perm (Fin k)) (x) {V : Finset (Fin k)}
    (hx : V=orbit p x) (card : V.card=3) :
    x≠p x ∧ x≠p (p x) ∧ p x≠p (p x) ∧ p (p (p x))=x ∧ V={x,p x,p (p x)} := by
  subst V
  have cyc := orbit_cyc p x
  have m := own p x
  have no : x≠p x := by
    intro h
    have H := (cyc.pow_apply_eq m (n:=1)).1 (by simpa using h.symm)
    rw [card] at H; norm_num at H
  have no' : x≠p (p x) := by
    intro h
    have H := (cyc.pow_apply_eq m (n:=2)).1 h.symm
    rw [card] at H; norm_num at H
  have no'' : p x≠p (p x) := fun h=> no (p.injective h)
  have close := cyc.pow_card_apply m
  rw [card] at close
  refine ⟨no,no',no'',close,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro a h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact m
    · exact mem_filter.mpr ⟨mem_univ _,Perm.SameCycle.rfl.apply_right⟩
    · exact mem_filter.mpr ⟨mem_univ _,Perm.SameCycle.rfl.apply_right.apply_right⟩
  · simp [card,no,no',no'']

private theorem local_formula {S : Faces M} (hS : S⊆inside M) {w} (hp : IsPatch w M)
    (V) (hV : V∈orbits M.turn) :
    localPairs S V = (if level S V=2 then 1 else 0) + (if level S V=3 then 3 else 0) := by
  classical
  obtain ⟨d,_,hV⟩ := mem_image.mp hV
  obtain hd|⟨hd,e,oe,same⟩ := hp.2.2.2.2.2.2.2.2.1 d
  · obtain ⟨h1,h2,h3,per,eqn⟩ := three_names M.turn d hV.symm (by simpa [←hV,degree] using hd)
    rw [eqn]
    by_cases a : d∈darts S <;> by_cases b : M.turn d∈darts S <;>
      by_cases c : M.turn (M.turn d)∈darts S <;>
      simp [localPairs,level,inter_comm _ (darts S),filter_insert,Finset.filter_singleton,
        per,a,b,c,h1,h2,h3]
  · have memV : e∈V := hV ▸ mem_filter.mpr ⟨mem_univ _,same⟩
    have ve := ((member M.turn (hV ▸ (mem_image.mpr ⟨d,mem_univ _,rfl⟩ : orbit M.turn d∈orbits M.turn)) e).1 memV).symm
    obtain ⟨ne,per,eqn⟩ := two_names M.turn e ve (by simpa [←hV,degree] using hd)
    rw [eqn]
    have A := not_outer hS oe
    by_cases b : M.turn e∈darts S <;>
      simp [localPairs,level,inter_comm _ (darts S),A,b,per]

def double (S : Faces M) := (darts S).filter (fun d=>M.flip d∈darts S)
private theorem double_size {S : Faces M} (hS : S⊆inside M) {w} (hp : IsPatch w M) :
    (double S).card=countLevel M S 2 + 3 * countLevel M S 3 := by
  classical
  rw [grouped M.turn]
  simp only [countLevel,card_filter,Finset.mul_sum,←sum_add_distrib]
  apply Finset.sum_congr rfl; intro V hV
  have eqn : V ∩ double S = (V ∩ darts S).filter (fun d=>M.turn d∈darts S) := by
    ext d;simp [double,around hS hp,and_assoc]
  rw [eqn,←localPairs,local_formula hS hp V hV]
  split_ifs <;> omega

def internalEdges (S : Faces M) := (double S).filter (fun d=>d<M.flip d)
private theorem even_double {S : Faces M} {w} (hp : IsPatch w M) :
    (double S).card = 2*(internalEdges S).card := by
  classical
  have eqn : double S = internalEdges S ∪ (internalEdges S).image M.flip := by
    ext d
    simp only [double,internalEdges,mem_filter,mem_union,mem_image]
    constructor
    · rintro h
      change d∈darts S ∧ M.flip d∈darts S at h
      by_cases hh : d<M.flip d
      · exact Or.inl ⟨h,hh⟩
      · right;refine ⟨M.flip d,⟨?_,?_⟩,(hp.1 _).1⟩
        · simpa [(hp.1 _).1] using And.intro h.2 h.1
        · rw [(hp.1 _).1];exact lt_of_le_of_ne (le_of_not_gt hh) (hp.1 _).2
    · rintro (h|⟨e,he,rfl⟩)
      · exact h.1
      · have h := he.1
        simpa [(hp.1 _).1] using And.intro h.2 h.1
  have dis : Disjoint (internalEdges S) ((internalEdges S).image M.flip) := by
    apply disjoint_left.mpr
    rintro d hd hi;obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have a := (mem_filter.mp hd).2;have b := (mem_filter.mp he).2
    rw [(hp.1 e).1] at a;omega
  calc _ = (internalEdges S).card+((internalEdges S).image M.flip).card := eqn ▸ card_union_of_disjoint dis
       _ = _ := by rw [card_image_of_injective _ M.flip.injective]; omega

theorem curvature_dvd {S : Faces M} (hS : S⊆inside M) {w} (hp : IsPatch w M) :
    (6:ℤ) ∣ (pent S:ℤ) + countLevel M S 1 - countLevel M S 2 := by
  have A := area hS hp
  have B := count_level_sum (S:=S) hp
  have C := double_size hS hp
  have E := even_double (S:=S) hp
  refine ⟨(S.card:ℤ) - ((internalEdges S).card:ℤ) + countLevel M S 3, ?_⟩
  omega

theorem two_pentagons {S : Faces M} (hS : S⊆inside M) {w} (hp : IsPatch w M)
    (lo : (0:ℤ)< (countLevel M S 1:ℤ)-countLevel M S 2)
    (hi : (countLevel M S 1:ℤ)-countLevel M S 2 ≤ 4) : 2 ≤ pent S := by
  obtain ⟨z,h⟩ := curvature_dvd hS hp
  omega

/-- One dart label, shared by both directions of each occupied edge. -/
def edgeID (M : MapData) (d : Fin M.size) := min d (M.flip d)
def edges (M : MapData) (S : Faces M) := (darts S).image (edgeID M)
def vertices (M : MapData) (S : Faces M) :=
  (orbits M.turn).filter (fun V=>0<level S V)

private theorem vertex_size {S : Faces M} {w} (hp : IsPatch w M) :
    (vertices M S).card = countLevel M S 1 + countLevel M S 2 + countLevel M S 3 := by
  classical
  simp only [vertices,countLevel,card_filter,←sum_add_distrib]
  apply Finset.sum_congr rfl;intro V hV
  have hh := level_le (S:=S) hp hV
  interval_cases H:level S V <;> simp

private theorem edge_reverse {w} (hp : IsPatch w M) (d) : edgeID M (M.flip d)=edgeID M d := by
  simp [edgeID,(hp.1 _).1,min_comm]
private theorem edge_labels {w} (hp : IsPatch w M) {d e} (eqn : edgeID M d=edgeID M e) :
    d=e ∨ d=M.flip e := by
  unfold edgeID at eqn
  rcases le_total d (M.flip d) with a|a <;> rcases le_total e (M.flip e) with b|b
  · exact Or.inl (by simpa [min_eq_left a,min_eq_left b] using eqn)
  · exact Or.inr (by simpa [min_eq_left a,min_eq_right b] using eqn)
  · have f : M.flip d=e := by simpa [min_eq_right a,min_eq_left b] using eqn
    exact Or.inr (M.flip.injective (f.trans (hp.1 _).1.symm))
  · apply Or.inl
    apply M.flip.injective
    simpa [min_eq_right a,min_eq_right b] using eqn

private theorem edge_size {S : Faces M} {w} (hp : IsPatch w M) :
    (edges M S).card + (internalEdges S).card = (darts S).card := by
  classical
  let C := darts S \ internalEdges S
  have agrees : C.image (edgeID M)=edges M S := by
    ext u
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨d,(mem_sdiff.mp hd).1,rfl⟩
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      by_cases inner : d∈internalEdges S
      · have hInner := mem_filter.mp inner
        have D := (mem_filter.mp hInner.1).2
        refine mem_image.mpr ⟨M.flip d,mem_sdiff.mpr ⟨D,?_⟩,edge_reverse hp d⟩
        intro h
        have opp := (mem_filter.mp h).2
        rw [(hp.1 _).1] at opp
        exact (not_lt_of_gt hInner.2) opp
      · exact mem_image.mpr ⟨d,mem_sdiff.mpr ⟨hd,inner⟩,rfl⟩
  have inj : Set.InjOn (edgeID M) C := by
    intro x hx y hy eqn
    obtain he|he := edge_labels hp eqn
    · exact he
    · have X := mem_sdiff.mp hx; have Y := mem_sdiff.mp hy
      subst x
      by_cases lt : y<M.flip y
      · exact False.elim (Y.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨Y.1,X.1⟩,lt⟩))
      · apply False.elim ∘ X.2
        have ne := (hp.1 y).2
        apply mem_filter.mpr
        simp only [double,mem_filter,(hp.1 _).1]
        exact ⟨⟨X.1,Y.1⟩,lt_of_le_of_ne (le_of_not_gt lt) ne⟩
  have sub : internalEdges S ⊆ darts S := fun _ hx=>(mem_filter.mp (mem_filter.mp hx).1).1
  rw [←agrees,card_image_of_injOn inj,show C = darts S \ internalEdges S from rfl,card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

/-- Count selected corners around a degree-two vertex directly from the two darts. -/
theorem level_two (S : Faces M) (d) (hd : degree M d=2) :
    level S (orbit M.turn d) =
      (if d∈darts S then 1 else 0) + (if M.turn d∈darts S then 1 else 0) := by
  classical
  obtain ⟨ne,_,eqn⟩ := two_names M.turn d rfl hd
  rw [eqn]
  by_cases A : d∈darts S <;> by_cases B : M.turn d∈darts S <;>
    simp [level,inter_comm _ (darts S),A,B,ne]

/-- Count selected corners around a cubic vertex directly from its three darts. -/
theorem level_three (S : Faces M) (d) (hd : degree M d=3) :
    level S (orbit M.turn d) =
      (if d∈darts S then 1 else 0) + (if M.turn d∈darts S then 1 else 0) +
      (if M.turn (M.turn d)∈darts S then 1 else 0) := by
  classical
  obtain ⟨p,q,r,_,eqn⟩ := three_names M.turn d rfl hd
  rw [eqn]
  by_cases A : d∈darts S <;> by_cases B : M.turn d∈darts S <;> by_cases C : M.turn (M.turn d)∈darts S <;>
    simp [level,inter_comm _ (darts S),A,B,C,p,q,r]

/-- Source-level incidence identity for any collection of pentagonal and
hexagonal interior faces. A vertex of level one contributes +1 and one of
level two contributes −1. No disk or connectivity condition is imposed. -/
theorem curvature {S : Faces M} (hS : S⊆inside M) {w} (hp : IsPatch w M) :
    (pent S:ℤ) + countLevel M S 1 - countLevel M S 2 =
      6 * ((vertices M S).card - ((edges M S).card:ℤ) + S.card) := by
  have A := area hS hp
  have B := count_level_sum (S:=S) hp
  have C := double_size hS hp
  have I := even_double (S:=S) hp
  have E := edge_size (S:=S) hp
  have V := vertex_size (S:=S) hp
  omega
#print axioms curvature
#print axioms curvature_dvd
#print axioms two_pentagons
end NanoconeCurvature
