import InnerDarts
/-! Consecutive cubic rim vertices and the ordered inner side of their common face. -/
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell Equiv
open private one_break from ShortArc
open private two_turns from RimChords
variable {M : MapData} {n : ℕ}
private theorem two_step (hp : IsPatch (boundary n) M) (d) (h:degree M (face M d)=2) :
    face M (M.flip (face M d))=M.flip d := by
  have H := two_turns h
  change M.turn (M.turn (M.turn (M.flip d))) = M.turn (M.flip d) at H
  simpa [face,Perm.mul_apply,(hp.1 _).1] using M.turn.injective H
private theorem three_step (hp : IsPatch (boundary n) M) (d) (h:degree M (face M d)=3) :
    face M (M.flip (M.turn (face M d)))=M.flip d := by
  have H := (NanoconeEar.cyclic M.turn (face M d)).pow_card_apply (own _ _)
  change (M.turn^degree M (face M d)) (face M d)=face M d at H
  rw [h] at H
  change M.turn (M.turn (M.turn (M.turn (M.flip d)))) = M.turn (M.flip d) at H
  simpa [face,Perm.mul_apply,(hp.1 _).1] using M.turn.injective H

set_option maxHeartbeats 2000000 in
theorem next_cubic (hn:0<n) (hp:IsPatch (boundary n) M) {d} (hd:d∈cubic M) :
    ∃ k:ℕ, (k=2 ∨ k=3) ∧ degree M ((face M^k) d)=3 ∧
      ∀ i, 0 < i → i < k → degree M ((face M^i) d)=2 := by
  obtain ⟨out,cub⟩ := Finset.mem_filter.mp hd
  let f:=face M
  have s := next_is_two hp out cub
  rcases hp.2.2.2.2.2.2.2.2.1 (f (f d)) with a|⟨a,_⟩
  · refine ⟨2,Or.inl rfl,a,?_⟩
    intro i lo hi
    have : i=1 := by omega
    simpa [this] using s
  · have b : degree M (f (f (f d)))=3 := by
      rcases hp.2.2.2.2.2.2.2.2.1 (f (f (f d))) with b|⟨b,_⟩
      · exact b
      · exfalso
        have out' : f d∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp out).2.apply_right⟩
        have B := one_break (k:=2) hn hp out' (by omega)
        have no : (0:ℕ)=1 := B (x:=0) (y:=1) ⟨by decide,s,a⟩ ⟨by decide,a,b⟩
        omega
    refine ⟨3,Or.inr rfl,b,?_⟩
    intro i lo hi
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · exact s
    · exact a

/-- Follow the actual inner face through both radial edges and the common rim edges.
The remaining part of that face has exactly F.card-(k+2) edges. -/
theorem sector (hn:0<n) (hp:IsPatch (boundary n) M) {d} (hd:d∈cubic M) :
    ∃ k:ℕ, (k=2 ∨ k=3) ∧ degree M ((face M^k) d)=3 ∧
      (∀ i, 0 < i → i < k → degree M ((face M^i) d)=2) ∧
      let F:=faceAcross M d
      let e:=(face M^k) d
      (F.card=5 ∨ F.card=6) ∧ F.card-(k+2)≤2 ∧
      ((face M^(F.card-(k+2))) (face M (M.turn d))=M.flip (M.turn e)) := by
  classical
  obtain ⟨k,gap,stop,between⟩ := next_cubic hn hp hd
  refine ⟨k,gap,stop,between,?_⟩
  let f:=face M
  let F:=faceAcross M d
  let e:=(f^k) d
  let q:=M.flip (M.turn e)
  have out: F∈rimFaces M := by rw [←actual_rim_image hn hp];exact Finset.mem_image_of_mem _ hd
  have sizes:=hp.2.2.2.2.2.2.2.2.2.1 F (Finset.mem_filter.mp out).1
  have short : k+2≤F.card := by omega
  have march : (f^(k+1)) q=M.turn d := by
    rcases gap with rfl|rfl
    · have I:=three_step hp (f d) stop
      have J:=two_step hp d (between 1 (by decide) (by decide))
      change f (f (f q))=M.turn d
      change f q=_ at I
      rw [I,J];simp [f,face,Perm.mul_apply,(hp.1 _).1]
    · have I:=three_step hp (f (f d)) stop
      have J:=two_step hp (f d) (between 2 (by decide) (by decide))
      have K:=two_step hp d (between 1 (by decide) (by decide))
      change f (f (f (f q)))=M.turn d
      change f q=_ at I
      change f (M.flip (f (f d)))=_ at J
      rw [I,J,K];simp [f,face,Perm.mul_apply,(hp.1 _).1]
  have same : f.SameCycle q (M.turn d) := march ▸ (Perm.SameCycle.rfl (f:=f) (x:=q)).pow_right
  have mem : q∈F := by
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    have D : f (M.flip d)=M.turn d := by simp [f,face,Perm.mul_apply,(hp.1 _).1]
    have A : f.SameCycle (M.flip d) (f (M.flip d)) := Perm.SameCycle.rfl.apply_right
    exact (D ▸ A).trans same.symm
  have back := (NanoconeEar.cyclic f (M.flip d)).pow_card_apply mem
  change (f^F.card) q=q at back
  change (F.card=5 ∨ F.card=6) ∧ F.card-(k+2)≤2 ∧ _
  refine ⟨sizes,by omega,?_⟩
  change (f^(F.card-(k+2))) (f (M.turn d))=q
  rw [←march]
  rw [show f ((f^(k+1)) q)=(f^(k+2)) q by rw [pow_succ' f (k+1),Perm.mul_apply]]
  rw [←Perm.mul_apply,←pow_add,Nat.sub_add_cancel short,back]
end NanoconeSectors
#print axioms NanoconeSectors.sector
