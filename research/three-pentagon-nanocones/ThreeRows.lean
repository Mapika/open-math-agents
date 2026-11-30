import WalkArea
namespace NanoconeFlow
open NanoconeDevelopment Finset
theorem three_rows (n:ℕ) (r:Fin n) (x w:ℕ→ℕ→Point)
    (steps:∀ j (u:Fin n), x j (u.val+1)=x j u.val+w j u.val ∧
      w j (u.val+1)=(turn60^[(if u=r then 1 else 0)+(if u.val+1=n then 1 else 0)]) (w j u.val))
    (link:∀j,x (j+1) 0=x j n ∧ w (j+1) 0=w j n) :
    let p:=r.val+1
    let q:=n-p
    (∑ j:Fin 3,∑u:Fin n, wedge (x j.val u.val) (x j.val (u.val+1)))=
      ((p:ℤ)^2+4*p*q+(q:ℤ)^2)*wedge (w 0 0) (turn60 (w 0 0)) :=by
  let p:=r.val+1
  let q:=n-p
  have row j:=row_area n r (x j) (w j) (steps j)
  let X (j:ℕ):=x j 0
  let D (j:ℕ):=w j 0
  have nextX (j:ℕ):X (j+1)=advanceN (advanceN (X j) (D j) p) (turn60 (D j)) q:=(link j).1.trans (row j).2.1
  have nextD (j:ℕ):D (j+1)=turn60 (turn60 (D j)):=(link j).2.trans (row j).1
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (∑u:Fin n,wedge (x 0 u.val) (x 0 (u.val+1)))+
    ((∑u:Fin n,wedge (x 1 u.val) (x 1 (u.val+1)))+(∑u:Fin n,wedge (x 2 u.val) (x 2 (u.val+1))))=_
  rw [(row 0).2.2,(row 1).2.2,(row 2).2.2]
  change (p:ℤ)*wedge (X 0) (D 0)+(q:ℤ)*wedge (advanceN (X 0) (D 0) p) (turn60 (D 0))+
    ((p:ℤ)*wedge (X 1) (D 1)+(q:ℤ)*wedge (advanceN (X 1) (D 1) p) (turn60 (D 1))+
     ((p:ℤ)*wedge (X 2) (D 2)+(q:ℤ)*wedge (advanceN (X 2) (D 2) p) (turn60 (D 2))))=_
  rw [nextX 1,nextD 1,nextX 0,nextD 0]
  change _= ((p:ℤ)^2+4*p*q+(q:ℤ)^2)*wedge (D 0) (turn60 (D 0))
  simp only [wedge,advanceN,turn60]
  ring
end NanoconeFlow
#print axioms NanoconeFlow.three_rows
