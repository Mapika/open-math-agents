import Contacts
/-! An ordered inner walk through every physical shell face, including sectors of length zero. -/
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell Equiv
open private two_step from Sectors
variable {M : MapData} {n : ℕ}
theorem reverse_prefix (hp : IsPatch (boundary n) M) {d : Fin M.size} {k : ℕ}
    (between : ∀ i, 0 < i → i < k → degree M ((face M ^ i) d)=2) :
    ∀ i < k, (face M ^ (i+1)) (M.flip ((face M ^ i) d))=M.turn d := by
  intro i hi
  induction i with
  | zero => simp [face,Perm.mul_apply,(hp.1 _).1]
  | succ i ih =>
    have deg : degree M (face M ((face M^i) d))=2 := by
      rw [←Perm.mul_apply,←pow_succ'];exact between (i+1) (by omega) hi
    have step := two_step hp ((face M^i) d) deg
    rw [pow_succ' (face M) i,Perm.mul_apply] at *
    rw [pow_succ (face M) (i+1),Perm.mul_apply,step]
    simpa only [pow_succ' (face M) i,Perm.mul_apply] using ih (by omega)

/-- The segment from the interior end of the initial spoke to the interior
end of the next spoke stays entirely off the exterior, including both endpoints.
The consecutive darts follow the boundary of the actual face. -/
theorem walk {g : Perm (Fin 3)} (hn : 0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    (d : Fin v.1.out.val.size) (hd:d∈cubic v.1.out.val) :
    let M:=v.1.out.val
    let f:=face M
    let F:=faceAcross M d
    ∃ k:ℕ, (k=2 ∨ k=3) ∧ degree M ((f^k) d)=3 ∧
      (∀ i, 0 < i → i < k → degree M ((f^i) d)=2) ∧
      (F.card=5 ∨ F.card=6) ∧ F.card-(k+2)≤2 ∧
      (f^(F.card-(k+2))) (f (M.turn d))=M.flip (M.turn ((f^k) d)) ∧
      ∀ j ≤ F.card-(k+2), ¬outerVertex M ((f^j) (f (M.turn d))) := by
  classical
  let M:=v.1.out.val
  let f:=face M
  let F:=faceAcross M d
  let p:=M.turn d
  have hp : IsPatch (boundary n) M := v.1.out.property
  obtain ⟨k,gap,stop,between,sz,short,last⟩ := sector hn hp hd
  refine ⟨k,gap,stop,between,sz,short,last,?_⟩
  have RF : F∈rimFaces M := by rw [←actual_rim_image hn hp];exact Finset.mem_image_of_mem _ hd
  have IN := (Finset.mem_filter.mp RF).1
  have hf := (Finset.mem_erase.mp IN).2
  have SD : starts M F d := ⟨(Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2,own _ _⟩
  obtain ⟨a,_,uniq⟩ := (NanoconeFixedShell.marked hn rot v).2.2.2.2 F RF
  have uq (e) (h:starts M F e) : e=d := (uniq e h).trans (uniq d SD).symm
  have D : f (M.flip d)=p := by simp [f,p,face,Perm.mul_apply,(hp.1 _).1]
  have mp : p∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,D ▸ Perm.SameCycle.rfl.apply_right⟩
  have cy : f.IsCycleOn F := NanoconeEar.cyclic f _
  have impossible {t : ℕ} (lo : 0<t) (hi : t<F.card) (eqn:(f^t) p=p) : False :=
    Nat.not_dvd_of_pos_of_lt lo hi ((cy.pow_apply_eq mp).1 eqn)
  intro j hj bad
  change j≤F.card-(k+2) at hj
  change outerVertex M ((f^j) (f p)) at bad
  let x:=(f^(j+1)) p
  have E : (f^j) (f p)=x := by simp [x,pow_succ,Perm.mul_apply]
  rw [E] at bad
  have hx:x∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mp).2.pow_right⟩
  rcases outer_origin hp IN SD uq (by omega) between stop hx bad with z | ⟨i,hi,z⟩
  · exact impossible (t:=j+1) (by omega) (by change F.card=5 ∨ F.card=6 at sz;omega) z
  · have chain:=reverse_prefix hp between i hi
    change (f^(i+1)) (M.flip ((f^i) d))=p at chain
    rw [←z] at chain
    change (f^(i+1)) ((f^(j+1)) p)=p at chain
    rw [←Perm.mul_apply,←pow_add] at chain
    exact impossible (by omega) (by change F.card=5 ∨ F.card=6 at sz;omega) chain

end NanoconeSectors
#print axioms NanoconeSectors.walk
