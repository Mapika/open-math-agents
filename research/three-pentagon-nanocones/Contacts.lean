import Sectors
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell Equiv
open private pair from RimEdges
variable {M : MapData} {n : ℕ}
private theorem contact_interval {F} (hp : IsPatch (boundary n) M) (hf' : F∈orbits (face M)) {d}
    (start : starts M F d) (uniq : ∀ e, starts M F e → e=d)
    (m : ℕ) (pos : 0 < m) (between : ∀ i, 0 < i → i < m → degree M ((face M^i) d)=2)
    (stop : degree M ((face M^m) d)=3) :
    ∀ i < (outside M).card, M.flip ((face M^i) d)∈F ↔ i < m := by
  let x (i : ℕ) := (face M^i) d
  have cyc : (face M).IsCycleOn (outside M) := NanoconeEar.cyclic _ _
  have out (i) : x i∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp start.1).2.pow_right⟩
  have succ_pos (i) : x (i+1)=face M (x i) := by simp [x,pow_succ',Perm.mul_apply]
  have nonstart {i} (lo : 0 < i) (hi : i < (outside M).card) (hit : M.flip (x i)∈F) : degree M (x i)≠3 := by
    intro bad
    have eqn := uniq (x i) ⟨out i,bad,hit⟩
    exact (Nat.not_dvd_of_pos_of_lt lo hi) ((cyc.pow_apply_eq start.1).1 eqn)
  intro i hi
  change M.flip (x i)∈F ↔ i < m
  induction i with
  | zero => simpa [pos,x] using start.2.2
  | succ i ih =>
    have IH := ih (by omega)
    by_cases before : i+1 < m
    · have deg := between (i+1) (by omega) before
      change degree M (x (i+1))=2 at deg; rw [succ_pos] at deg
      have J := (pair hp hf' (x i) deg).1 (IH.2 (by omega))
      rw [succ_pos]
      exact iff_of_true J before
    · refine iff_of_false (fun hit => ?_) before
      have bad := nonstart (by omega : 0 < i+1) hi hit
      by_cases eqn : i+1=m
      · exact bad (eqn.symm ▸ stop)
      · have deg := ((hp.2.2.2.2.2.2.2.2.1 _).resolve_left bad).1
        rw [succ_pos] at hit deg
        have := IH.1 ((pair hp hf' (x i) deg).2 hit)
        omega

/-- Within a face with a unique cubic start, every rim vertex is encountered on
the reversed run of exterior darts or at the radial dart at its start. -/
theorem outer_origin (hp : IsPatch (boundary n) M) {F d k}
    (hF : F∈inside M) (start : starts M F d) (uniq : ∀ e, starts M F e → e=d)
    (pos : 0 < k) (between : ∀ i, 0 < i → i < k → degree M ((face M^i) d)=2)
    (stop : degree M ((face M^k) d)=3) {x} (hx:x∈F) (outer:outerVertex M x) :
    x=M.turn d ∨ ∃ i < k, x=M.flip ((face M^i) d) := by
  have hf := (Finset.mem_erase.mp hF).2
  have cyc : (face M).IsCycleOn (outside M) := NanoconeEar.cyclic _ _
  by_cases h : M.flip x∈outside M
  · obtain ⟨i,hi,E⟩ := cyc.exists_pow_eq start.1 h
    have I : M.flip ((face M^i) d)∈F := by rw [E,(hp.1 _).1];exact hx
    exact Or.inr ⟨i,(contact_interval hp hf start uniq k pos between stop i hi).1 I,
      by rw [E,(hp.1 _).1]⟩
  have hX : x∉outside M := by
    intro out
    exact (Finset.mem_erase.mp hF).1 ((NanoconeEar.face_of_mem hf hx).symm.trans
      (NanoconeEar.face_of_mem (by exact Finset.mem_image.mpr ⟨M.root,Finset.mem_univ _,rfl⟩) out))
  obtain ⟨e,he,ce,E⟩ := spoke_at_vertex hp outer hX h
  have D : (face M) (M.flip e)=x := by rw [E];simp [face,Perm.mul_apply,(hp.1 _).1]
  have rev : (face M).SameCycle x (M.flip e) := D ▸ Perm.SameCycle.rfl.apply_left
  have H : M.flip e ∈ F := by
    rw [←NanoconeEar.face_of_mem hf hx];exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rev⟩
  exact Or.inl (E.trans (congrArg M.turn (uniq e ⟨he,ce,H⟩)))

end NanoconeSectors
#print axioms NanoconeSectors.outer_origin
