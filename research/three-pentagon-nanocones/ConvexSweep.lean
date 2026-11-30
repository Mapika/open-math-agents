import Crossings
namespace NanoconeFlow
open NanoconeDevelopment Finset
theorem loop_closes (n:ℕ) (r:Fin n) (x w:ℕ→ℕ→Point)
    (steps:∀ j (u:Fin n), x j (u.val+1)=x j u.val+w j u.val ∧
      w j (u.val+1)=(turn60^[(if u=r then 1 else 0)+(if u.val+1=n then 1 else 0)]) (w j u.val))
    (link:∀j,x (j+1) 0=x j n ∧ w (j+1) 0=w j n): x 3 0=x 0 0:=by
  let p:=r.val+1
  let q:=n-p
  let X (j:ℕ):=x j 0
  let D (j:ℕ):=w j 0
  have row j:=row_area n r (x j) (w j) (steps j)
  have nextX (j:ℕ):X (j+1)=advanceN (advanceN (X j) (D j) p) (turn60 (D j)) q:=(link j).1.trans (row j).2.1
  have nextD (j:ℕ):D (j+1)=turn60 (turn60 (D j)):=(link j).2.trans (row j).1
  change X (2+1)=X 0
  rw [nextX 2,nextD 1,nextX 1,nextD 0,nextX 0]
  ext <;> simp only [advanceN,turn60] <;> ring

/-- On a six-run convex circuit the color's signed crossings total at most one. -/
theorem loop_bound (n:ℕ) (r:Fin n) (x w:ℕ→ℕ→Point) (k:Fin 6) (hk:w 0 0=dirs k)
    (steps:∀ j (u:Fin n), x j (u.val+1)=x j u.val+w j u.val ∧
      w j (u.val+1)=(turn60^[(if u=r then 1 else 0)+(if u.val+1=n then 1 else 0)]) (w j u.val))
    (link:∀j,x (j+1) 0=x j n ∧ w (j+1) 0=w j n):
    (∑j:Fin 3,∑u:Fin n,crossing (x j.val u.val) (x j.val (u.val+1)))≤1 :=by
  let p:=r.val+1
  have d (j:ℕ):w (j+1) 0=turn60 (turn60 (w j 0)):=(link j).2.trans (row_area n r (x j) (w j) (steps j)).1
  have l0:=row_bound n r (x 0) (w 0) (steps 0)
  have l1:=row_bound n r (x 1) (w 1) (steps 1)
  have l2:=row_bound n r (x 2) (w 2) (steps 2)
  dsimp only at l0 l1 l2
  rw [←(link 0).1,hk] at l0
  rw [←(link 1).1,d 0,hk] at l1
  rw [←(link 2).1,loop_closes n r x w steps link,d 1,d 0,hk] at l2
  have h:=six_debits (x 0 0) (x 0 p) (x 1 0) (x 1 p) (x 2 0) (x 2 p) k
  dsimp only [p] at h
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (∑ u:Fin n, crossing (x 0 u.val) (x 0 (u.val+1)))+
    ((∑u:Fin n,crossing (x 1 u.val) (x 1 (u.val+1)))+
     (∑u:Fin n,crossing (x 2 u.val) (x 2 (u.val+1)))) ≤ 1
  linarith only [l0,l1,l2,h]
end NanoconeFlow
#print axioms NanoconeFlow.loop_bound
