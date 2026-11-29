import EarLevels
import Curvature
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeChordCycle NanoconeRimChords NanoconeCurvature Equiv
namespace NanoconeEar

theorem level_counts {M w} (hp : IsPatch w M) {a k} (ha : a∈outside M)
    (hk : 0<k) (kl : k<(outside M).card) (bk : degree M ((face M^k) a)=3)
    (ch : M.flip (M.turn a)=M.turn ((face M^k) a)) (f : Face M → Bit) (ext : f (incidentFace M a)=0)
    (rim : ∀ i<(outside M).card,f (incidentFace M (M.flip ((face M^i) a)))=if i<k then 1 else 0)
    (across : ∀ x, f (incidentFace M x)≠f (incidentFace M (M.flip x)) ↔ arcEdge hp a k x) :
    countLevel M (selected f) 1 = 2 + ((Finset.Ioo 0 k).filter (fun i=>degree M ((face M^i) a)=2)).card ∧
    countLevel M (selected f) 2 = ((Finset.Ioo 0 k).filter (fun i=>degree M ((face M^i) a)=3)).card := by
  classical
  let P := (outside M).card
  let u i := (face M^i) a
  have cy := cyclic (face M) M.root
  have out i : u i∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.pow_right⟩
  let S t := (Finset.range P).filter (fun i => localLevel f (u i)=t)
  have count t (ht : t=1 ∨ t=2) : (S t).card=countLevel M (selected f) t := by
    apply Finset.card_bij (fun i _ => orbit M.turn (u i))
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp hi).2⟩
    · intro i hi j hj eqn
      have mem : u i∈orbit M.turn (u j) := eqn ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.rfl⟩
      have same := hp.2.2.2.2.2.2.2.1 (u i) (u j)
        ((Finset.mem_filter.mp (out i)).2.symm.trans (Finset.mem_filter.mp (out j)).2) (Finset.mem_filter.mp mem).2.symm
      exact ((cy.pow_apply_eq_pow_apply ha).1 same).eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    · intro v hv
      obtain ⟨H,eqn⟩ := Finset.mem_filter.mp hv
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp H
      change localLevel f d=t at eqn
      obtain ⟨b,hb,bd⟩ := mixed_outer hp f ha ch across (ht.imp (eqn.trans ·) (eqn.trans ·))
      obtain ⟨i,hi,bi⟩ := cy.exists_pow_eq ha hb
      have ot : orbit M.turn (u i)=orbit M.turn d := sameOrb _ (by change M.turn.SameCycle ((face M^i) a) d;rw [bi];exact bd)
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,?_⟩,ot⟩
      exact (congrArg (fun v => (v ∩ (selected f).biUnion id).card) ot).trans eqn
  have lv i (hi : i<P) := arc_level hp f ha hk kl bk ext rim i hi
  let deg i := degree M (u i)
  let T c := (Finset.Ioo 0 k).filter (fun i=>deg i=c)
  have eq1 : S 1={0,k} ∪ T 2 := by
    ext i
    simp only [S,T,Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ioo]
    by_cases o : i<P
    · rw [lv i o];change (_ ∧ (if _ then 1 else if _ then deg i-1 else 0)=1) ↔ _
      have vals : deg i=3 ∨ deg i=2 := (hp.2.2.2.2.2.2.2.2.1 (u i)).imp_right (fun H => H.1)
      rcases vals with dg|dg <;> simp only [dg] <;> split_ifs <;> norm_num <;> aesop (add safe (by omega))
    · have kP : k<P := kl;omega
  have eq2 : S 2=T 3 := by
    ext i
    simp only [S,T,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioo]
    by_cases o : i<P
    · rw [lv i o];change (_ ∧ (if _ then 1 else if _ then deg i-1 else 0)=2) ↔ _
      have vals : deg i=3 ∨ deg i=2 := (hp.2.2.2.2.2.2.2.2.1 (u i)).imp_right (fun H => H.1)
      rcases vals with dg|dg <;> simp only [dg] <;> split_ifs <;> norm_num <;> aesop (add safe (by omega))
    · have kP : k<P := kl;omega
  have dis : Disjoint ({0,k} : Finset ℕ) (T 2) := by
    rw [Finset.disjoint_left];intro i hi hx
    have bounds := Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi;omega
  rw [←count 1 (Or.inl rfl),←count 2 (Or.inr rfl),eq1,eq2,Finset.card_union_of_disjoint dis]
  simp [show 0≠k by omega,T,deg,u]
end NanoconeEar
#print axioms NanoconeEar.level_counts
