import NormalChart
namespace NanoconeFlow
open Finset
abbrev Pose:=Point×Point
def leg (n r:ℕ) (p:Pose):ℕ→Pose
  | 0=>p
  | t+1=>let s:=leg n r p t
         (s.1+s.2,(turn60^[(if t=r then 1 else 0)+(if t+1=n then 1 else 0)]) s.2)
def rowStart (n r:ℕ):ℕ→Pose
  | 0=>((0,0),(1,0))
  | j+1=>leg n r (rowStart n r j) n
def rimPoint (n r j u:ℕ):Point:=(leg n r (rowStart n r j) u).1

theorem normalized_rim {n} (r:Fin n) (x w:ℕ→ℕ→Point)
    (steps:∀j (u:Fin n),x j (u.val+1)=x j u.val+w j u.val ∧
      w j (u.val+1)=(turn60^[(if u=r then 1 else 0)+(if u.val+1=n then 1 else 0)]) (w j u.val))
    (link:∀j,x (j+1) 0=x j n ∧ w (j+1) 0=w j n)
    (origin:x 0 0=0) (axis:w 0 0=(1,0)):
    ∀j u,u≤n → x j u=rimPoint n r.val j u:=by
  have inner (j u) (hu:u≤n):
      (x j u,w j u)=leg n r.val (x j 0,w j 0) u:=by
    induction u with
    | zero=>rfl
    | succ u ih=>
      let t:Fin n:=⟨u,by omega⟩
      have eqn: (t=r) ↔ u=r.val :=Fin.ext_iff
      obtain ⟨a,b⟩:=steps j t
      change x j (u+1)=x j u+w j u at a
      simp only [eqn] at b
      dsimp only [leg];rw [←ih (by omega)]
      exact Prod.ext a b
  have start (j): (x j 0,w j 0)=rowStart n r.val j:=by
    induction j with
    | zero=>exact Prod.ext origin axis
    | succ j ih=>change _=leg n r.val (rowStart n r.val j) n
                 rw [←ih,←inner j n le_rfl];exact Prod.ext (link j).1 (link j).2
  intro j u hu
  exact congrArg Prod.fst ((inner j u hu).trans (by rw [start j]))

def phaseCount (n r:ℕ) (o:Point) (down:Bool):ℤ:=
  ∑j:Fin 3,∑u:Fin n,crossing (sample o down (rimPoint n r j.val u.val))
                                (sample o down (rimPoint n r j.val (u.val+1)))
end NanoconeFlow
#print axioms NanoconeFlow.normalized_rim
