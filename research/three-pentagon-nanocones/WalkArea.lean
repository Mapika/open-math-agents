import RotationTable
namespace NanoconeFlow
open NanoconeDevelopment Finset
abbrev Point:=ℤ×ℤ
def advanceN (a b:Point) (j:ℕ):Point:=(a.1+(j:ℤ)*b.1,a.2+(j:ℤ)*b.2)
@[simp] theorem advanceN_zero (a b:Point):advanceN a b 0=a:=by ext <;> simp [advanceN]
@[simp] theorem advanceN_succ (a b:Point) (j:ℕ):advanceN a b (j+1)=advanceN a b j+b:=by
  ext <;> simp [advanceN,add_mul] <;> ring
theorem wedge_step (a b:Point) (j:ℕ):wedge (advanceN a b j) (advanceN a b (j+1))=wedge a b :=by
  simp only [wedge,advanceN,Nat.cast_succ];ring

/-- A side of n physical spokes consists of two straight lattice segments.
Both prescribed turns still apply when the second segment has length zero. -/
theorem row_area (n:ℕ) (r:Fin n) (x w:ℕ→Point)
    (steps:∀ u:Fin n, x (u.val+1)=x u.val+w u.val ∧
      w (u.val+1)=(turn60^[(if u=r then 1 else 0)+(if u.val+1=n then 1 else 0)]) (w u.val)) :
    let p:=r.val+1
    let q:=n-p
    w n=turn60 (turn60 (w 0)) ∧
    x n=advanceN (advanceN (x 0) (w 0) p) (turn60 (w 0)) q ∧
    (∑ u:Fin n,wedge (x u.val) (x (u.val+1)))=
      (p:ℤ)*wedge (x 0) (w 0)+(q:ℤ)*wedge (advanceN (x 0) (w 0) p) (turn60 (w 0)) :=by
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
  have fin (a b:Point) (len:ℕ):
      (∑ k∈range len,wedge (advanceN a b k) (advanceN a b (k+1)))=(len:ℤ)*wedge a b :=by simp only [wedge_step,sum_const,card_range,nsmul_eq_mul]
  refine ⟨by rw [wi _ le_rfl,if_pos rfl],?_,?_⟩
  · exact (plen ▸ second q le_rfl).trans (by rw [first p le_rfl])
  · rw [Fin.sum_univ_eq_sum_range (fun j=>wedge (x j) (x (j+1)))]
    change (∑ j∈range n,wedge (x j) (x (j+1)))=_
    rw [show range n=range (p+q) from congrArg range plen.symm,sum_range_add]
    have f: (∑ j∈range p,wedge (x j) (x (j+1)))=(p:ℤ)*wedge (x 0) (w 0) :=by
      rw [←fin _ _ p];apply sum_congr rfl
      intro j h;have hj:=mem_range.mp h
      rw [first j hj.le,first (j+1) hj]
    have s: (∑ j∈range q,wedge (x (p+j)) (x (p+j+1)))=(q:ℤ)*wedge (x p) (turn60 (w 0)):=by
      rw [←fin _ _ q];apply sum_congr rfl
      intro j h;have hj:=mem_range.mp h
      rw [second j hj.le,show p+j+1=p+(j+1) by omega,second (j+1) hj]
    rw [f,s,first p le_rfl]
end NanoconeFlow
#print axioms NanoconeFlow.row_area
