import Noncrossing
import EarPentagons
namespace NanoconeShortChord
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimChords NanoconeEar Equiv

theorem radial_endpoint {M w} (hp : IsPatch w M) {x} (ch : chord M x) :
    ∃ a∈outside M, degree M a=3 ∧ x=M.turn a := by
  obtain ⟨⟨a,ha,va⟩,_,xin,xout⟩ := ch
  have cyc := cyclic M.turn a
  have ar : a∈orbit M.turn a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
  obtain ⟨i,hi,eqn⟩ := cyc.exists_pow_eq ar (Finset.mem_filter.mpr ⟨Finset.mem_univ _,va⟩)
  change i<degree M a at hi
  have not_last : M.turn x≠a := by
    intro bad
    have edge : face M (M.flip x)=a := by simp [face,Perm.mul_apply,(hp.1 x).1,bad]
    have insideD : (face M).symm a∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.symm_apply_right⟩
    rw [←edge,Equiv.symm_apply_apply] at insideD;exact xout insideD
  have excludes : i+1≠degree M a := by
    intro z;apply not_last;rw [←eqn];have C := cyc.pow_card_apply ar;change (M.turn^degree M a) a=a at C;simpa only [←z,pow_succ',Perm.mul_apply] using C
  have iz : i≠0 := by rintro rfl;simp only [pow_zero,Perm.one_apply] at eqn;exact xin (eqn ▸ ha)
  rcases hp.2.2.2.2.2.2.2.2.1 a with deg|⟨deg,_⟩
  · have : i=1 := by omega
    exact ⟨a,ha,deg,by simpa [this] using eqn.symm⟩
  · omega

theorem to_radial {M w} (hp : IsPatch w M) {x} (ch : chord M x) :
    ∃ a∈outside M, ∃ b∈outside M, degree M a=3 ∧ degree M b=3 ∧ M.flip (M.turn a)=M.turn b := by
  have rev : chord M (M.flip x) := by
    obtain ⟨a,b,c,d⟩ := ch;exact ⟨b,by simpa [(hp.1 x).1] using a,d,by simpa [(hp.1 x).1] using c⟩
  obtain ⟨a,ha,da,eqn⟩ := radial_endpoint hp ch
  obtain ⟨b,hb,db,E⟩ := radial_endpoint hp rev
  exact ⟨a,ha,b,hb,da,db,eqn ▸ E⟩

theorem forward_symmetry {M n} (hn : 0<n) (hp : IsPatch (boundary n) M) {h : Perm (Fin M.size)}
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1) :
    ∃ g : Perm (Fin M.size), Commute g M.flip ∧ Commute g M.turn ∧
      ∀ a∈outside M,g a=(face M^(2*n+1)) a := by
  obtain ⟨t,cases,shift⟩ := NanoconeRimPhases.shift_on_entire_rim hn hp cf ct ord ne
  rcases cases with rfl|rfl
  · exact ⟨h,cf,ct,by simpa using shift⟩
  · refine ⟨h^2,cf.pow_left 2,ct.pow_left 2,fun a ha => ?_⟩
    have ha' : h a∈outside M := (preserves_outside hn hp cf ct) ▸ Finset.mem_image_of_mem _ ha
    rw [pow_two,Perm.mul_apply,shift _ ha',shift _ ha,←Perm.mul_apply,←pow_add]
    have sum : (2*n+1)*2+(2*n+1)*2 = (2*n+1)+(outside M).card := by rw [outside_length hp];omega
    rw [sum,pow_add,Perm.mul_apply];congr 1;exact (cyclic _ _).pow_card_apply ha

/-- Some orientation of any interior boundary chord has the two endpoints
strictly less than one side apart under a nontrivial third-turn symmetry. -/
theorem short {M n} (hn : 0<n) (hp : IsPatch (boundary n) M) {h : Perm (Fin M.size)}
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1)
    {x} (ch : chord M x) : ∃ a∈outside M, ∃ k, 0<k ∧ k<2*n+1 ∧ degree M a=3 ∧
    degree M ((face M^k) a)=3 ∧ M.flip (M.turn a)=M.turn ((face M^k) a) := by
  obtain ⟨g,gf,gt,shift⟩ := forward_symmetry hn hp cf ct ord ne
  obtain ⟨a,ha,b,hb,da,db,edge⟩ := to_radial hp ch
  let L := 2*n+1
  have circ : (outside M).card=3*L := outside_length hp
  have cyc := cyclic (face M) M.root
  have ab : a≠b := by rintro rfl;exact (hp.1 _).2 edge
  obtain ⟨k,hk,position⟩ := cyc.exists_pow_eq ha hb
  change k<(outside M).card at hk
  have pos : 0<k := by
    by_contra! z
    exact ab (by simpa [show k=0 by omega] using position)
  have forbid {i d e} (hd : d∈outside M) (he : e∈outside M) (loc : (face M^i) d=e)
      (chord' : M.flip (M.turn d)=M.turn e) (lo : L ≤ i) (hi : i<2*L) : False := by
    have translated : M.flip (M.turn ((face M^L) d))=M.turn ((face M^(i+L)) d) := by
      have A : ∀ y, g (M.flip (M.turn y))=M.flip (M.turn (g y)) := fun y =>
        (DFunLike.congr_fun gf.eq (M.turn y)).trans (congrArg M.flip (DFunLike.congr_fun gt.eq y))
      have B := congrArg g chord'
      have T : g (M.turn e)=M.turn (g e) := DFunLike.congr_fun gt.eq e
      change ∀ a∈outside M,g a=(face M^L) a at shift
      rw [A,T,shift _ hd,shift _ he,←loc] at B
      rw [Nat.add_comm i L,pow_add (face M) L i,Perm.mul_apply]
      exact B
    by_cases equal : i=L
    · subst i
      rw [loc,←chord',(hp.1 _).1] at translated
      have T := ((cyc.pow_apply_eq hd).1 (show (face M^(L+L)) d=d from (M.turn.injective translated).symm))
      change (outside M).card ∣ L+L at T
      have : (outside M).card≤L+L := Nat.le_of_dvd (by dsimp [L];omega) T
      dsimp [L] at *;omega
    · exact NanoconeNoncrossing.noncrossing hp hd (by dsimp [L];omega) (by omega) (by dsimp [L];omega) (by omega) (loc ▸ chord') translated
  by_cases short : k < L
  · exact ⟨a,ha,k,pos,short,da,position ▸ db,position ▸ edge⟩
  have big : 2*L≤k := by by_contra! bad;exact forbid ha hb position edge (by omega) bad
  let t := (outside M).card-k
  have closes : (face M^t) b=a := by rw [←position,←Perm.mul_apply,←pow_add,show t+k=(outside M).card by dsimp [t];omega];exact cyc.pow_card_apply ha
  have reverse : M.flip (M.turn b)=M.turn a := by rw [←edge,(hp.1 _).1]
  have small : t < L := by by_contra! bad;exact forbid hb ha closes reverse bad (by dsimp [t,L] at *;omega)
  exact ⟨b,hb,t,by dsimp [t];omega,small,db,closes ▸ da,closes ▸ reverse⟩
end NanoconeShortChord
#print axioms NanoconeShortChord.short
