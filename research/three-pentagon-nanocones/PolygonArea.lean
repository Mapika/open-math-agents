import DiskArea
namespace NanoconeDevelopment
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeCore NanoconeParity Finset Equiv
noncomputable section
def sideLengths (p q:ℕ) : Fin 6→ℕ := ![p,q,p,q,p,q]
def corners (p q:ℕ) : Fin 6→ℤ×ℤ :=
  ![(0,0),(p,0),(p,q),(0,(p:ℤ)+q),(-(q:ℤ),(p:ℤ)+q),(-(q:ℤ),q)]
def directions : Fin 6→ℤ×ℤ := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def atSide (p q:ℕ) (i:Fin 6) (j:ℕ) : ℤ×ℤ :=
  let a:=corners p q i
  let u:=directions i
  (a.1+(j:ℤ)*u.1,a.2+(j:ℤ)*u.2)
abbrev Boundary (p q:ℕ) := (i:Fin 6) × Fin (sideLengths p q i)
theorem lattice_area (p q:ℕ) :
    (∑ z:Boundary p q, wedge (atSide p q z.1 z.2.val) (atSide p q z.1 (z.2.val+1))) =
      ((p:ℤ)+q)^2+2*p*q := by
  have constant (i:Fin 6) (j:ℕ) : wedge (atSide p q i j) (atSide p q i (j+1)) =
      wedge (corners p q i) (directions i) := by
    simp only [wedge,atSide,Nat.cast_add,Nat.cast_one];ring
  rw [Fintype.sum_sigma]
  simp only [constant,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [Fin.sum_univ_succ,corners,directions,sideLengths,wedge]
  ring

/-- To compute the literal core size it suffices to realize the unit
triangles and the directed boundary sides. No embeddedness hypothesis is needed. -/
theorem core_area {g:Perm (Fin 3)} {n r} (hn:0<n) (hr:r<n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) (p:Face v.1.out.val→ℤ×ℤ)
    (unit:∀ V∈interiorVertices v.1.out.val, (∑ d∈V.val,dartCross p d)=1)
    (sides:Boundary r (n-r) ≃ ↥(ends v.1.out.val))
    (start:∀ i j, p (incidentFace v.1.out.val (sides ⟨i,j⟩).val)=atSide r (n-r) i j.val)
    (stop:∀ i j, p (incidentFace v.1.out.val (v.1.out.val.flip (sides ⟨i,j⟩).val))=
      atSide r (n-r) i (j.val+1)) :
    2*((core v.1.out.val).card:ℤ)=((n:ℤ)-1)*(n-2)+2*r*(n-r) := by
  have A:=unit_area hn rot v p unit
  have S : (∑d∈ends v.1.out.val,dartCross p d)=((r:ℤ)+(n-r:ℕ))^2+2*r*(n-r:ℕ) := by
    rw [←Finset.sum_attach]
    change (∑d:↥(ends v.1.out.val),dartCross p d.val)=_
    rw [←sides.sum_comp (fun d=>dartCross p d.val)]
    convert lattice_area r (n-r) using 1
    apply Finset.sum_congr rfl; rintro ⟨i,j⟩ _
    simp only [dartCross,start,stop]
  rw [S,Nat.cast_sub hr.le] at A
  linarith only [A, sq_nonneg ((n:ℤ)-r)]
end
end NanoconeDevelopment
#print axioms NanoconeDevelopment.core_area
