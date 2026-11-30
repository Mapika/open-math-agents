import OrderedSpokes
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconeRotation NanoconePlanarCut NanoconeRimChords NanoconeSectors NanoconeParity NanoconeRimStarts NanoconeRimOffsets NanoconeDevelopment Equiv Finset
noncomputable section
def turn60 (v:ℤ×ℤ):ℤ×ℤ := (-v.2,v.1+v.2)
private theorem turn_law : ∀ b:ZMod 2,∀ i:ZMod 3, ∀ a c:Bool,
    let l:ℕ:=2-(if a then 1 else 0)-(if c then 1 else 0);
    -latticeVec (b+l) (i+1+l) =
      (turn60^[ (if a then 1 else 0)+(if c then 1 else 0)]) (-latticeVec b i) :=by decide

/-- The actual side-point before the u-th spoke and its outgoing displacement.
Choosing u=n evaluates the starting spoke of the next side. -/
def atCubic {M:MapData} (a:Fin M.size) (fwd:Bool) (n j u:ℕ):Fin M.size:=
  (face M ^ (j*(2*n+1) + 2*u + (if fwd then 2 else 0) + u/n)) a

theorem at_cubic {M:MapData} {n:ℕ} (a:Fin M.size) (fwd:Bool) (j) (u:Fin n):
    atCubic a fwd n j u=cubicAt a fwd j u := by
  cases fwd <;> simp [atCubic,cubicAt,phaseIndex,Nat.div_eq_of_lt u.isLt,Nat.add_assoc]

theorem end_side {M:MapData} {n:ℕ} (hn:0<n) (a:Fin M.size) (fwd:Bool) (j):
    atCubic a fwd n j n=atCubic a fwd n (j+1) 0 :=by
  simp only [atCubic,Nat.div_self hn,Nat.zero_div,Nat.mul_zero,Nat.add_zero,Nat.add_mul,Nat.one_mul]
  congr 2;omega

/-- At each exterior spoke the next boundary point is one unit displacement
away. Only the pentagon and side-end positions turn, each by sixty degrees. -/
theorem physical_vectors {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) {a} (ha:a∈outside v.1.out.val) (fwd:Bool)
    (word:boundaryWord v.1.out.val a=if fwd then boundary n else (boundary n).reverse)
    (P: Face v.1.out.val→ℤ×ℤ)
    (b : Fin v.1.out.val.size → ZMod 2) (i : Fin v.1.out.val.size → ZMod 3)
    (turn : ∀ d, ¬outerVertex v.1.out.val d → b (v.1.out.val.turn d)=b d ∧ i (v.1.out.val.turn d)=i d+1)
    (rev : ∀ d∈innerMark v.1.out.val, b (v.1.out.val.flip d)=b d+1 ∧ i (v.1.out.val.flip d)=i d)
    (delta: ∀ d, ¬outerVertex v.1.out.val d →
      P (incidentFace v.1.out.val d)-P (incidentFace v.1.out.val (v.1.out.val.flip d))=latticeVec (b d) (i d)):
    let M:=v.1.out.val
    let s j u:=spokeEnd M (atCubic a fwd n j u)
    let x j u:=P (incidentFace M (s j u))
    let w j u:=-latticeVec (b (s j u)) (i (s j u))
    ∃ r:Fin n,good M (cubicAt a fwd 0 r) ∧ ∀ j (u:Fin n), x j (u.val+1)=x j u.val+w j u.val ∧
      w j (u.val+1)=(turn60^[(if u=r then 1 else 0)+(if u.val+1=n then 1 else 0)]) (w j u.val) :=by
  classical
  let M:=v.1.out.val
  let f:=face M
  obtain ⟨r,mark,H⟩:=phase_turns hn rot v ha fwd word b i turn rev
  obtain ⟨_,degreeAt⟩:=global_phase hn rot v ha fwd word
  refine ⟨r,mark,fun j u => ?_⟩
  let d:=cubicAt a fwd j u
  let k:ℕ:=if u.val+1=n then 3 else 2
  have hu:=u.isLt
  have next : atCubic a fwd n j (u.val+1)=(f^k) d:=by
    dsimp only [atCubic,d,cubicAt]
    rw [←Perm.mul_apply,←pow_add]
    by_cases h:u.val+1=n
    · simp only [h,Nat.div_self hn,k,if_pos h]; cases fwd <;> simp only [phaseIndex,Bool.false_eq_true,if_false,if_true] <;> congr 2 <;> omega
    · have ht:u.val+1<n:=by omega
      simp only [Nat.div_eq_of_lt ht,k,if_neg h]; cases fwd <;> simp only [phaseIndex,Bool.false_eq_true,if_false,if_true] <;> congr 2 <;> omega
  have hd:d∈cubic M:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.pow_right⟩,(degreeAt j (phaseIndex fwd u)).1.mpr ⟨_,rfl⟩⟩
  have ofd:=end_off hn rot v (mem_image_of_mem (spokeEnd M) hd)
  have dd:=delta _ ofd
  obtain ⟨_,conn,hb,hi⟩:=H j u
  dsimp only
  rw [at_cubic,next,conn]
  constructor
  · exact by rw [←dd]; abel
  · rw [hb,hi]
    simpa only [decide_eq_true_eq] using turn_law (b (spokeEnd M d)) (i (spokeEnd M d)) (decide (u=r)) (decide (u.val+1=n))
end
end NanoconeFlow
#print axioms NanoconeFlow.physical_vectors
