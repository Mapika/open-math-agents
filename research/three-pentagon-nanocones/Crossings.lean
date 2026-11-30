import CellCount
namespace NanoconeFlow
open NanoconeDevelopment Finset

def rightHalf (z:Point):ℤ:=if 0<z.1 then 1 else 0
def debit (a z d:Point):ℤ:=if d.1<0 then rightHalf a-rightHalf z else 0
def crossing (a z:Point):ℤ:=wedge (color a) (color z)

private theorem one_cross (z d:Point):crossing z (z+d) ≤ debit z (z+d) d:=by
  rcases z with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  simp only [crossing,debit,rightHalf,color,wedge,Prod.mk_add_mk]
  split_ifs <;> first | decide | omega

private theorem segment (a d:Point) (k:ℕ):
    (∑t∈range k,crossing (advanceN a d t) (advanceN a d (t+1)))≤debit a (advanceN a d k) d:=by
  induction k with
  | zero=>simp [debit]
  | succ k ih=>
    rw [sum_range_succ,advanceN_succ]
    have h:=one_cross (advanceN a d k) d
    unfold debit at ih h ⊢
    split_ifs at ih h ⊢ <;> omega

theorem row_bound (n:ℕ) (r:Fin n) (x w:ℕ→Point)
    (steps:∀ u:Fin n, x (u.val+1)=x u.val+w u.val ∧
      w (u.val+1)=(turn60^[(if u=r then 1 else 0)+(if u.val+1=n then 1 else 0)]) (w u.val)) :
    let p:=r.val+1
    (∑u:Fin n,crossing (x u.val) (x (u.val+1))) ≤
      debit (x 0) (x p) (w 0)+debit (x p) (x n) (turn60 (w 0)) :=by
  let p:=r.val+1
  let q:=n-p
  have pn:p≤n:=r.isLt
  have plen:p+q=n:=Nat.add_sub_of_le pn
  have wi (t:ℕ) (ht:t≤n):w t=if t=n then turn60 (turn60 (w 0)) else if p≤t then turn60 (w 0) else w 0 :=by
    induction t with
    | zero =>
      have np:0<n:=Nat.zero_lt_of_lt r.isLt
      simp [Nat.ne_of_lt np,p]
    | succ t ih =>
      let u:Fin n:=⟨t,by omega⟩
      have eqn: (u=r) ↔ t=r.val :=Fin.ext_iff
      have a: w (t+1)=(turn60^[(if t=r.val then 1 else 0)+(if t+1=n then 1 else 0)]) (w t) :=by
        simpa only [eqn,u] using (steps u).2
      rw [a,ih (by omega)]
      have nw:t≠n:=by omega
      simp only [if_neg nw]
      split_ifs <;> first | (exfalso;dsimp only [p] at *;omega) | rfl
  have first (j:ℕ) (hj:j≤p) : x j=advanceN (x 0) (w 0) j:=by
    induction j with
    | zero=>simp
    | succ j ih=>
      have jt:j<n:=by omega
      have eqn: w j=w 0:=by rw [wi j jt.le,if_neg jt.ne,if_neg (by omega)]
      rw [(steps ⟨j,jt⟩).1,eqn,ih (by omega),advanceN_succ]
  have second (j:ℕ) (hj:j≤q): x (p+j)=advanceN (x p) (turn60 (w 0)) j :=by
    induction j with
    | zero=>simp
    | succ j ih =>
      have jt:p+j<n:=by omega
      have eqn:w (p+j)=turn60 (w 0):=by rw [wi _ jt.le,if_neg jt.ne,if_pos (by omega)]
      change x ((p+j)+1)=_
      rw [(steps ⟨p+j,jt⟩).1,eqn,ih (by omega),advanceN_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j=>crossing (x j) (x (j+1)))]
  change (∑j∈range n,crossing (x j) (x (j+1)))≤_
  rw [show range n=range (p+q) from congrArg range plen.symm,sum_range_add]
  apply add_le_add
  · have f:=segment (x 0) (w 0) p
    rw [first p le_rfl]
    exact le_trans (le_of_eq (sum_congr rfl (fun j h=>by
      rw [first j (mem_range.mp h).le,first (j+1) (mem_range.mp h)]))) f
  · have f:=segment (x p) (turn60 (w 0)) q
    rw [(congrArg x plen.symm).trans (second q le_rfl)]
    exact le_trans (le_of_eq (sum_congr rfl (fun j h=>by
      rw [second j (mem_range.mp h).le,show p+j+1=p+(j+1) by omega,second (j+1) (mem_range.mp h)]))) f

/-- The x-components of the six ordered lattice directions are negative
on two cyclically adjacent runs. Their two debits telescope. -/
theorem six_debits (u v w x y z:Point) (k:Fin 6):
    let a:=dirs k
    let b:=turn60 a
    let c:=turn60 b
    let d:=turn60 c
    let e:=turn60 d
    let f:=turn60 e
    debit u v a+debit v w b+debit w x c+debit x y d+debit y z e+debit z u f≤1 :=by
  have bounds (p:Point):0≤rightHalf p ∧ rightHalf p≤1:=by unfold rightHalf;split <;> decide
  have U:=bounds u
  have V:=bounds v
  have W:=bounds w
  have X:=bounds x
  have Y:=bounds y
  have Z:=bounds z
  fin_cases k <;> norm_num [dirs,turn60,debit] <;> omega

end NanoconeFlow
#print axioms NanoconeFlow.row_bound
