import ThreeRows
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconeRotation NanoconeCore NanoconePlanarCut NanoconeRimChords NanoconeRimOffsets NanoconeSectors NanoconeParity NanoconeDevelopment Equiv Finset
open private coreSub from CoreRank
noncomputable section
private theorem unit_axis : ∀ b:ZMod 2,∀ i:ZMod 3,wedge (-latticeVec b i) (turn60 (-latticeVec b i))=1:=by decide

/-- The deep-hexagon count at the unique physical pentagon-start position
for the marked boundary, with both orientations of the word allowed. -/
theorem marked_area {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g)
    {a} (ha:a∈outside v.1.out.val) (fwd:Bool)
    (word:boundaryWord v.1.out.val a=if fwd then boundary n else (boundary n).reverse)
    (r:Fin n) (at_mark:good v.1.out.val (cubicAt a fwd 0 r)) :
    2*((core v.1.out.val).card:ℤ)=((n:ℤ)-1)*(n-2)+2*((r.val:ℤ)+1)*((n:ℤ)-1-r.val) :=by
  classical
  let M:=v.1.out.val
  have hp:=v.1.out.property
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
  have hex:∀F∈core M,F.card=6:=by
    intro F hf
    have hI:=(coreSub M) hf
    refine (hp.2.2.2.2.2.2.2.2.2.1 F hI).resolve_left (fun fs=>?_ )
    exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hI,every_pentagon_on_rim hp cf ct (preserves_outside hn hp cf ct) ord ne F (mem_filter.mpr ⟨hI,fs⟩)⟩)
  obtain ⟨P,b,i,turn,rev,delta,unit⟩:=coordinate_frame hp hex
  let S j u:=spokeEnd M (atCubic a fwd n j u)
  let x j u:=P (incidentFace M (S j u))
  let w j u:=-latticeVec (b (S j u)) (i (S j u))
  obtain ⟨r',at_mark',step⟩:=physical_vectors hn rot v ha fwd word P b i turn rev delta
  obtain ⟨q,_,uq⟩:=unique_offset hn hp cf ct ord ne ha fwd word
  have eqn:r'=r:=(uq r' (by simpa [cubicAt,phaseIndex] using at_mark')).trans (uq r (by simpa [cubicAt,phaseIndex] using at_mark)).symm
  subst r'
  have link (j:ℕ) : x (j+1) 0=x j n ∧ w (j+1) 0=w j n :=by
    dsimp only [x,w,S]
    rw [end_side hn]
    exact ⟨rfl,rfl⟩
  have A:=three_rows n r x w step link
  have axis:wedge (w 0 0) (turn60 (w 0 0))=1:=unit_axis _ _
  dsimp only at A
  rw [axis,mul_one] at A
  obtain ⟨_,degreeAt⟩:=global_phase hn rot v ha fwd word
  have sides := scheduled hn rot v ha fwd word (dartCross P)
  have cp (j:Fin 3) (u:Fin n):
      dartCross P (spokeEnd M (cubicAt a fwd j.val u))=wedge (x j.val u.val) (x j.val (u.val+1)) :=by
    let d:=cubicAt a fwd j.val u
    have cu:d∈NanoconeRimStarts.cubic M:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.pow_right⟩,(degreeAt j.val (phaseIndex fwd u)).1.mpr ⟨_,rfl⟩⟩
    have dd:=delta _ (end_off hn rot v (mem_image_of_mem (spokeEnd M) cu))
    have next:= (step j.val u).1
    change x j.val (u.val+1)=x j.val u.val+w j.val u.val at next
    rw [next]
    dsimp only [x,w,S,dartCross];rw [at_cubic,← dd]
    congr 1;abel
  have exact_area : (∑d∈ends M,dartCross P d)=_ := sides.trans (Eq.trans (by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro u _
    exact cp j u) A)
  have ar:=unit_area hn rot v P unit
  rw [exact_area] at ar
  rw [Nat.cast_sub r.isLt,Nat.cast_succ] at ar
  linarith only [ar]

/-- Every three-cycle fixed patch has a core size in the phase list. -/
theorem fixed_area {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1) (v:ConeCount.Symmetric.fixed n g):
    ∃ s:Fin n, 2*((core v.1.out.val).card:ℤ)=((n:ℤ)-1)*(n-2)+2*(s.val:ℤ)*((n:ℤ)-s.val) :=by
  have hp:=v.1.out.property
  obtain ⟨a,ha,ww⟩:=hp.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨fwd,word⟩:∃ fwd:Bool,boundaryWord v.1.out.val a=if fwd then boundary n else (boundary n).reverse:=by
    rcases ww with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨r,hr,_⟩:=marked_unique_offset hn rot v ha fwd word
  have ar:=marked_area hn rot v ha fwd word r (by simpa [cubicAt,phaseIndex] using hr)
  refine ⟨⟨n-(r.val+1),by have :=r.isLt;omega⟩,?_⟩
  change _= ((n:ℤ)-1)*(n-2)+2*((n-(r.val+1):ℕ):ℤ)*((n:ℤ)-((n-(r.val+1):ℕ):ℤ))
  rw [Nat.cast_sub r.isLt,Nat.cast_succ]
  linarith only [ar]
end
end NanoconeFlow
#print axioms NanoconeFlow.fixed_area

#print axioms NanoconeFlow.marked_area
