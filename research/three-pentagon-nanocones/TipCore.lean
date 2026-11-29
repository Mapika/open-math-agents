import TipWord
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts Equiv
namespace NanoconeTipCore
open NanoconeTipWord

theorem cyc {k} (p : Perm (Fin k)) (d) : p.IsCycleOn (orbit p d) := by
  have mem u : u ∈ orbit p d ↔ p.SameCycle d u := by simp [orbit]
  refine ⟨⟨fun _ hu => (mem _).2 ((mem _).1 hu).apply_right,p.injective.injOn,?_⟩,
    fun _ ha _ hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩
theorem own {k} (p : Perm (Fin k)) (d) : d∈orbit p d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
theorem sameOrb {k} (p : Perm (Fin k)) {d e} (h : p.SameCycle d e) : orbit p d=orbit p e := by
  ext i;simp only [orbit,Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨h.symm.trans,h.trans⟩

def pos (j : Fin 3) : Fin 9 := ⟨3*j.val,by omega⟩
def p (M : MapData) (a : Fin M.size) (j : Fin 3) := M.turn (u M a (pos j))
def q (M : MapData) (a : Fin M.size) (j : Fin 3) := M.flip (p M a j)
private theorem pos_next : ∀j : Fin 3,pos (j+1)=pos j+3 := by decide
private theorem fix {M : MapData} (x) : (M.turn^degree M x) x=x := (cyc M.turn x).pow_card_apply (own _ _)
theorem out {M : MapData} {a} (ha : a∈outside M) (i : Fin 9) : u M a i∈outside M :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.pow_right⟩

theorem turnTwo {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) {i j : Fin 9}
    (next : i+1=j) (deg:degree M (u M a j)=2) : M.turn (u M a j)=M.flip (u M a i) := by
  have H := fix (u M a j);rw [deg,pow_two,Perm.mul_apply] at H
  apply M.turn.injective;rw [H,←next];exact (NanoconeTipWord.next hp ha _).symm

theorem turnThree {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) {i j : Fin 9}
    (next : i+1=j) (deg:degree M (u M a j)=3) : M.turn (M.turn (u M a j))=M.flip (u M a i) := by
  have H := fix (u M a j);rw [deg] at H
  apply M.turn.injective;change M.turn (M.turn (M.turn (u M a j)))=_
  change M.turn (M.turn (M.turn (u M a j)))=u M a j at H
  rw [H,←next];exact (NanoconeTipWord.next hp ha _).symm

theorem pOff {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (cub:degree M a=3) (j) : p M a j∉outside M := by
  intro hit
  have o := out ha (pos j)
  have E := hp.2.2.2.2.2.2.2.1 _ _ ((Finset.mem_filter.mp o).2.symm.trans (Finset.mem_filter.mp hit).2) Perm.SameCycle.rfl.apply_right
  have dd := ((cyc M.turn _).pow_apply_eq (own M.turn _) (n:=1)).1 (by simpa [p] using E.symm)
  change degree M (u M a (pos j))∣1 at dd
  rw [anchored hp ha cub] at dd;simp [pos] at dd

theorem qOff {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (cub:degree M a=3) (j) : q M a j∉outside M := by
  have base : pos j-1+1=pos j := by abel
  have deg : degree M (u M a (pos j))=3 := by rw [anchored hp ha cub];simp [pos]
  have F : face M (q M a j)=M.flip (u M a (pos j-1)) := by
    simpa only [face,Perm.mul_apply,q,p,(hp.1 _).1] using turnThree hp ha base deg
  intro H
  have ok := (Finset.mem_filter.mp H).2.apply_right
  rw [F] at ok
  exact flip_not_outside hp (out ha _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩)

theorem tip_degree {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (cub:degree M a=3) (j) : degree M (q M a j)=3 := by
  rcases hp.2.2.2.2.2.2.2.2.1 (q M a j) with three|⟨two,e,he,s⟩
  · exact three
  · obtain ⟨i,hi,eqn⟩ := (cyc M.turn _).exists_pow_eq (own M.turn _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩)
    change i<degree M (q M a j) at hi;rw [two] at hi
    exfalso
    interval_cases i
    · simp only [pow_zero,Perm.one_apply] at eqn
      exact qOff hp ha cub j (eqn.symm ▸ he)
    · change M.turn (q M a j)=e at eqn
      have U : face M (p M a j)=e := eqn
      have ext : (face M).symm e∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.symm_apply_right⟩
      rw [←U,Equiv.symm_apply_apply] at ext;exact pOff hp ha cub j ext

theorem sector {M} (hp:IsPatch (boundary 1) M) {a} (ha:a∈outside M) (cub:degree M a=3) (j : Fin 3) :
    (face M^4) (q M a (j+1))=p M a j := by
  let s:=pos j
  have congr3 : pos (j+1)=s+3 := pos_next j
  have dg : degree M (u M a (pos (j+1)))=3 := by rw [anchored hp ha cub];simp [pos]
  have d1 : degree M (u M a (s+1))=2 := by rw [anchored hp ha cub];dsimp only [s];fin_cases j <;> decide
  have d2 : degree M (u M a (s+2))=2 := by rw [anchored hp ha cub];dsimp only [s];fin_cases j <;> decide
  have edge1 : face M (q M a (j+1))=M.flip (u M a (s+2)) := by
    simpa only [face,Perm.mul_apply,q,p,(hp.1 _).1] using turnThree hp ha (i:=s+2) (by rw [congr3];abel) dg
  have edge2 : face M (M.flip (u M a (s+2)))=M.flip (u M a (s+1)) := by
    simpa only [face,Perm.mul_apply,(hp.1 _).1] using turnTwo hp ha (i:=s+1) (by abel) d2
  have edge3 : face M (M.flip (u M a (s+1)))=M.flip (u M a s) := by
    simpa only [face,Perm.mul_apply,(hp.1 _).1] using turnTwo hp ha rfl d1
  change face M (face M (face M (face M (q M a (j+1)))))=p M a j
  rw [edge1,edge2,edge3];simp [face,Perm.mul_apply,(hp.1 _).1,p,s]

theorem radial_cycle {M} (hp:IsPatch (boundary 1) M) {a} {F} (pent : F∈pentagons M) (st : starts M F a) :
    ∀ j : Fin 3, M.turn (q M a j)=q M a (j+1) := by
  let f:=face M
  have ha:=st.1;have cub:=st.2.1
  have pent0 : (orbit f (q M a 1)).card=5 := by
    obtain ⟨hf,card⟩ := Finset.mem_filter.mp pent
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hf).2
    have s : f.SameCycle (q M a 1) (p M a 0) := by
      rw [←sector hp ha cub 0];exact Perm.SameCycle.rfl.pow_right
    have e : f (M.flip a)=p M a 0 := by simp [u,f,face,p,pos,Perm.mul_apply,(hp.1 _).1]
    have c : f.SameCycle t (q M a 1) := ((Finset.mem_filter.mp st.2.2).2.apply_right).trans (e.symm ▸ s.symm)
    rw [sameOrb f c.symm];exact card
  have rule j : (M.turn (q M a j)=q M a (j+1)) ∨
      M.turn (M.flip (M.turn (q M a j)))=q M a (j+1) := by
    let x:=q M a (j+1)
    have inside : orbit f x∈OMA.S_oeis_a197988.inside M :=
      Finset.mem_erase.mpr ⟨fun e => qOff hp ha cub _ (e ▸ own _ _),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
    have closes := (cyc f x).pow_card_apply (own f x)
    rcases hp.2.2.2.2.2.2.2.2.2.1 _ inside with H|H
    · rw [H,show (5:ℕ)=1+4 by decide,pow_add,Perm.mul_apply,sector hp ha cub j] at closes;exact Or.inl closes
    · rw [H,show (6:ℕ)=2+4 by decide,pow_add,Perm.mul_apply,sector hp ha cub j] at closes;exact Or.inr closes
  have E0 : M.turn (q M a 0)=q M a 1 := by
    have X := (cyc f _).pow_card_apply (own f (q M a 1));rw [pent0] at X
    have sec : (f^4) (q M a 1)=p M a 0 := sector hp ha cub 0
    rw [show (5:ℕ)=1+4 by decide,pow_add,Perm.mul_apply,sec] at X;exact X
  have cube j : M.turn (M.turn (M.turn (q M a j)))=q M a j := by
    have E := fix (q M a j);rw [tip_degree hp ha cub] at E;exact E
  have NE j : M.turn (M.turn (q M a j))≠q M a j := by
    intro bad;have H := ((cyc M.turn _).pow_apply_eq (own M.turn _) (n:=2)).1 bad
    change degree M (q M a j)∣2 at H;rw [tip_degree hp ha cub] at H;norm_num at H
  have E1 : M.turn (q M a 1)=q M a 2 := by
    rcases rule 1 with H|H;exact H
    rcases rule 2 with G|G
    · change M.turn (q M a 2)=q M a 0 at G
      have C:=cube 2;rw [G,E0] at C;exact C
    · change M.turn (M.flip (M.turn (q M a 2)))=q M a 0 at G
      change M.turn (M.flip (M.turn (q M a 1)))=q M a 2 at H
      have C:=cube 0;rw [E0] at C
      have W := M.turn.injective (G.trans C.symm)
      have W' := congrArg M.flip W
      rw [(hp.1 _).1] at W'
      exact False.elim (NE 2 (by rw [W'];exact H))
  have E2:=cube 0;rw [E0,E1] at E2
  intro j;fin_cases j <;> assumption

theorem anchor {M : MapData} (hp:IsPatch (boundary 1) M) :
    ∃ a∈outside M, degree M a=3 ∧ ∀j:Fin 3,M.turn (q M a j)=q M a (j+1) := by
  obtain ⟨a,ha,F,hF,five,hit⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have p : F∈pentagons M := Finset.mem_filter.mpr ⟨hF,five⟩
  obtain ⟨d,st,_⟩ := unique_rim_start (by decide) hp p ⟨a,ha,hit⟩
  exact ⟨d,st.1,st.2.1,radial_cycle hp p st⟩
end NanoconeTipCore
#print axioms NanoconeTipCore.anchor
