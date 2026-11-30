import PhysicalArea
namespace NanoconeFlow
open NanoconeDevelopment Finset
def color (z:Point):Point:=if 0<z.1 then (1,0) else if 0<z.2 then (0,1) else (0,0)
def sample (o:Point) (down:Bool) (z:Point):Point:=if down then o-z else z-o
def tile (o:Point) (down:Bool):Finset Point:=
  if down then {o,o-(1,0),o-(0,1)} else {o,o+(1,0),o+(0,1)}
def tri (x y z:Point):ℤ:=wedge x y+wedge y z+wedge z x

def dirs : Fin 6 → Point := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
theorem is_dir : ∀b:ZMod 2,∀i:ZMod 3,∀d:Bool,∃k:Fin 6,
    (if d then latticeVec b i else -latticeVec b i)=dirs k ∧
    (if d then latticeVec b (i+1) else -latticeVec b (i+1))=turn60 (turn60 (dirs k)) := by decide

/-- Only the triangle whose barycenter has triple coordinate (1,1) has
nonzero area after the quadrant coloring. The orientation is positive. -/
theorem special_triangle (x:Point) (k:Fin 6) :
    let y:=x+dirs k
    let z:=y+turn60 (turn60 (dirs k))
    tri (color x) (color y) (color z)=if x+y+z=(1,1) then 1 else 0 :=by
  obtain ⟨x,y⟩:=x
  fin_cases k <;>
    norm_num [dirs,turn60,tri,color,wedge,Prod.mk_add_mk,Prod.mk.injEq] <;>
    split_ifs <;> first | rfl | omega
end NanoconeFlow
