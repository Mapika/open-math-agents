import LatticeCompass
import Ribbon
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeRimChords NanoconeRotation NanoconeRimStarts NanoconeParity NanoconeSectors NanoconeInnerShell Equiv Finset
open private orbit_same from PlanarCut

private theorem outer_turn {M : MapData} {d : Fin M.size} :
    outerVertex M (M.turn d) ↔ outerVertex M d := by
  constructor
  · rintro ⟨u,hu,s⟩
    exact ⟨u,hu,s.trans Perm.SameCycle.rfl.apply_left⟩
  · rintro ⟨u,hu,s⟩
    exact ⟨u,hu,s.apply_right⟩

/-- The ordered boundary steps join head to tail. A sector with l interior
edges advances the two lattice labels by l and l+1, including l=0. -/
theorem sector_direction {g : Perm (Fin 3)} {n} (hn : 0<n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g)
    (b : Fin v.1.out.val.size → ZMod 2) (i : Fin v.1.out.val.size → ZMod 3)
    (turn : ∀ d, ¬outerVertex v.1.out.val d → b (v.1.out.val.turn d)=b d ∧ i (v.1.out.val.turn d)=i d+1)
    (rev : ∀ d∈innerMark v.1.out.val, b (v.1.out.val.flip d)=b d+1 ∧ i (v.1.out.val.flip d)=i d)
    (d : Fin v.1.out.val.size) (hd : d∈cubic v.1.out.val) :
    let M:=v.1.out.val
    ∃ k : ℕ, (k=2 ∨ k=3) ∧ degree M ((face M^k) d)=3 ∧
      (∀ j, 0<j → j<k → degree M ((face M^j) d)=2) ∧
      let l := (faceAcross M d).card-(k+2)
      let s := spokeEnd M d
      let t := spokeEnd M ((face M^k) d)
      l≤2 ∧ incidentFace M t=incidentFace M (M.flip s) ∧
      b t=b s+(l:ZMod 2) ∧ i t=i s+1+(l:ZMod 3) := by
  classical
  let M:=v.1.out.val
  let f:=face M
  let s:=spokeEnd M d
  have hp:=v.1.out.property
  obtain ⟨k,gap,stop,between,_,short,last,off⟩:=walk hn rot v d hd
  let l:=(faceAcross M d).card-(k+2)
  let x (j:ℕ):=(f^j) (entry M d)
  change x l=spokeEnd M ((f^k) d) at last
  change ∀ j≤l, ¬outerVertex M (x j) at off
  have start : x 0=M.turn s := by simp [x,entry_eq,s]
  have next (j:ℕ) : x (j+1)=M.turn (M.flip (x j)) := by simp [x,pow_succ',Perm.mul_apply,f,face]
  have os : ¬outerVertex M s := (outer_turn.not).mp (start ▸ off 0 (Nat.zero_le _))
  have first:=turn s os
  have count (j:ℕ) (hj:j≤l) :
      b (x j)=b s+(j:ZMod 2) ∧ i (x j)=i s+1+(j:ZMod 3) := by
    induction j with
    | zero => simpa [start] using first
    | succ j ih =>
      obtain ⟨be,ie⟩:=ih (by omega)
      have ofl : ¬outerVertex M (M.flip (x j)) :=
        outer_turn.not.mp (next j ▸ off (j+1) hj)
      have mk : x j∈innerMark M:=mem_filter.mpr ⟨mem_univ _,off j (by omega),ofl⟩
      obtain ⟨bf,ifr⟩:=rev _ mk
      obtain ⟨bt,it⟩:=turn _ ofl
      rw [next,bt,it,bf,ifr,be,ie,Nat.cast_succ,Nat.cast_succ]
      constructor <;> abel
  refine ⟨k,gap,stop,between,short,?_,?_⟩
  · change incidentFace M (spokeEnd M ((f^k) d))=incidentFace M (M.flip s)
    rw [←last]
    have hinc:incidentFace M (x l)=incidentFace M (entry M d):=orbit_same _ Perm.SameCycle.rfl.pow_left
    rw [hinc]
    have hs:M.flip s=M.turn d:=(hp.1 _).1
    rw [hs]
    exact orbit_same _ Perm.SameCycle.rfl.apply_left
  · have h:=count l (le_refl _)
    rw [last] at h
    exact h

end NanoconeFlow
#print axioms NanoconeFlow.sector_direction
