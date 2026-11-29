import OMAStatements.S_oeis_a197988
/-! Concrete side-one source patch with three rim pentagons, as in Brinkmann–Van Cleemput. -/
namespace NanoconeTip
open OMA.S_oeis_a197988 Equiv Relation
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
/-- Darts 0–8 point round the exterior. Their opposites are 9–17.
Darts 18–20 point radially inward and have opposites 21–23. -/
def flipTable : Array (Fin 24) := #[9,10,11,12,13,14,15,16,17,0,1,2,3,4,5,6,7,8,21,22,23,18,19,20]
def turnTable : Array (Fin 24) := #[18,9,10,19,12,13,20,15,16,1,2,3,4,5,6,7,8,0,17,11,14,22,23,21]
def backTable : Array (Fin 24) := #[17,9,10,11,12,13,14,15,16,1,2,19,4,5,20,7,8,18,0,3,6,23,21,22]
def vertexTable : Array (ℕ) := #[0,3,4,1,5,6,2,7,8,3,4,1,5,6,2,7,8,0,0,1,2,9,9,9]
/-- For each deleted vertex, a hub and a tree on the surviving darts.
Each row of the parent and distance tables is indexed by dart number. -/
def rootTable : Array (Fin 24) := #[1,0,0,0,0,0,0,0,0,0]
def parentTable : Array (Fin 24) := #[
  0,1,10,11,12,13,20,15,16,1,1,2,3,4,20,6,7,17,18,11,23,22,19,22,
  0,9,10,3,13,14,20,16,17,0,1,11,4,5,20,7,8,0,0,19,23,18,21,21,
  0,9,10,19,12,13,6,16,17,0,1,2,3,4,14,7,8,0,0,22,20,18,21,21,
  0,1,11,19,12,14,20,16,17,9,2,19,3,5,20,7,8,0,0,22,23,18,21,21,
  0,9,2,19,12,14,20,16,17,0,10,19,3,5,20,7,8,0,0,22,23,18,21,21,
  0,9,10,19,4,14,20,16,17,0,1,2,12,5,20,7,8,0,0,22,23,18,21,21,
  0,9,10,19,12,5,20,16,17,0,1,2,3,13,20,7,8,0,0,22,23,18,21,21,
  0,9,10,19,12,14,20,7,17,0,1,2,3,5,20,15,8,0,0,22,23,18,21,21,
  0,9,10,19,12,14,20,15,8,0,1,2,3,5,20,6,16,0,0,22,23,18,21,21,
  0,9,10,11,12,14,15,16,17,0,1,2,3,4,6,7,8,0,0,11,6,21,22,23]
def depthTable : Array (ℕ) := #[
  0,0,2,4,6,8,8,10,12,1,1,3,5,7,8,9,11,0,0,4,7,6,5,6,
  0,2,4,0,8,6,5,4,2,1,3,0,9,7,5,5,3,1,1,0,4,2,3,3,
  0,2,4,5,7,9,0,4,2,1,3,5,6,8,0,5,3,1,1,4,0,2,3,3,
  0,0,6,5,7,6,5,4,2,0,7,5,6,7,5,5,3,1,1,4,4,2,3,3,
  0,2,0,5,7,6,5,4,2,1,0,5,6,7,5,5,3,1,1,4,4,2,3,3,
  0,2,4,5,0,6,5,4,2,1,3,5,0,7,5,5,3,1,1,4,4,2,3,3,
  0,2,4,5,7,0,5,4,2,1,3,5,6,0,5,5,3,1,1,4,4,2,3,3,
  0,2,4,5,7,6,5,0,2,1,3,5,6,7,5,0,3,1,1,4,4,2,3,3,
  0,2,4,5,7,6,5,7,0,1,3,5,6,7,5,6,0,1,1,4,4,2,3,3,
  0,2,4,6,8,8,6,4,2,1,3,5,7,9,7,5,3,1,1,6,7,0,0,0]

def atD (t : Array (Fin 24)) (d : Fin 24) := t[d.val]?.getD 0
def flip : Perm (Fin 24) := ⟨atD flipTable, atD flipTable, by decide +kernel, by decide +kernel⟩
def turn : Perm (Fin 24) := ⟨atD turnTable, atD backTable, by decide +kernel, by decide +kernel⟩
abbrev model : MapData := ⟨24,flip,turn,0⟩
def vertex (d : Fin 24) : ℕ := vertexTable[d.val]?.getD 0

private theorem indexed {p : Equiv.Perm (Fin 24)} {tag : Fin 24 → ℕ} {offset : Fin 24 → ℕ}
    {period : Fin 24 → ℕ} (step : ∀ d, tag (p d)=tag d)
    (back : ∀ a b, tag a=tag b → (p^((offset b + period a - offset a)%period a)) a=b) :
    ∀ a b, p.SameCycle a b ↔ tag a=tag b := by
  intro a b
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp
    | succ k ih => simpa [pow_succ',Perm.mul_apply,step] using ih
  · intro h
    let k : ℕ := (offset b + period a - offset a)%period a
    refine ⟨(k:ℤ), ?_⟩
    rw [zpow_natCast]; exact back a b h
private def labelsOffset (d : Fin 24) : ℕ := (#[0,0,0,0,0,0,0,0,0,1,1,2,1,1,2,1,1,2,1,1,1,0,1,2] : Array ℕ)[d.val]?.getD 0
private def labelsPeriod (d : Fin 24) : ℕ := (#[3,2,2,3,2,2,3,2,2,2,2,3,2,2,3,2,2,3,3,3,3,3,3,3] : Array ℕ)[d.val]?.getD 0
private theorem labels : ∀ a b : Fin 24, model.turn.SameCycle a b ↔ vertex a=vertex b := indexed (p:=model.turn) (tag:=vertex) (offset:=labelsOffset) (period:=labelsPeriod) (by decide +kernel) (by decide +kernel)
private def hub (v : Fin 24) : Fin 24 := rootTable[vertex v]?.getD 0
private def parent (v d : Fin 24) : Fin 24 := parentTable[24*vertex v+d.val]?.getD 0
private def dist (v d : Fin 24) : ℕ := depthTable[24*vertex v+d.val]?.getD 0
private theorem route : ∀ v d, vertex v≠vertex d → d≠hub v →
    vertex v≠vertex (parent v d) ∧ (vertex d=vertex (parent v d) ∨ model.flip d=parent v d) ∧
    dist v (parent v d)<dist v d := by decide +kernel
private theorem flip_laws : ∀ d, model.flip (model.flip d)=d ∧ model.flip d≠d := by decide +kernel
private theorem path_to (v d : Fin 24) (hd : vertex v≠vertex d) :
    ReflTransGen (avoiding model v) d (hub v) := by
  by_cases h : d=hub v
  · exact h ▸ ReflTransGen.refl
  obtain ⟨hs,e,lt⟩ := route v d hd h
  have step : avoiding model v d (parent v d) :=
    ⟨fun c=>hd ((labels _ _).1 c), fun c=>hs ((labels _ _).1 c), e.imp_left (labels _ _).2⟩
  exact (ReflTransGen.single step).trans (path_to v (parent v d) hs)
termination_by dist v d
private theorem avpaths (v d e : Fin 24) (d0 : ¬model.turn.SameCycle v d) (e0 : ¬model.turn.SameCycle v e) :
    ReflTransGen (avoiding model v) d e := by
  let : Std.Symm (avoiding model v) := ⟨by
    intro x y h
    refine ⟨h.2.1,h.1,?_⟩
    rcases h.2.2 with c|c
    · exact Or.inl c.symm
    · exact Or.inr (c ▸ (flip_laws x).1)⟩
  exact (path_to v d (fun h=>d0 ((labels _ _).2 h))).trans
    (Std.Symm.symm _ _ (path_to v e (fun h=>e0 ((labels _ _).2 h))))
private theorem paths (d e : Fin 24) : ReflTransGen (adjacent model) d e := by
  have spare : ∀ d e : Fin 24, ∃ v : Fin 24, vertex v≠vertex d ∧ vertex v≠vertex e := by decide +kernel
  obtain ⟨v,h,k⟩ := spare d e
  exact ReflTransGen.mono (r:=avoiding model v) (fun _ _ h=>h.2.2) d e (avpaths v d e (fun x=>h ((labels _ _).1 x)) (fun x=>k ((labels _ _).1 x)))

private def faceTable : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,1,1,2,2,2,3,3,3,1,2,3,3,1,2]
private def faceID (d : Fin 24) := faceTable[d.val]?.getD 0
private def cell (d : Fin 24) := (Finset.univ : Finset (Fin 24)).filter (fun e => vertex d=vertex e)
private def region (d : Fin 24) := (Finset.univ : Finset (Fin 24)).filter (fun e => faceID d=faceID e)
private def exterior : Finset (Fin 24) := {0,1,2,3,4,5,6,7,8}
private def interior : Finset (Finset (Fin 24)) := {{9,18,22,11,10},{12,19,23,14,13},{15,20,21,17,16}}

private def faceLabelsOffset (d : Fin 24) : ℕ := (#[0,1,2,3,4,5,6,7,8,0,4,3,0,4,3,0,4,3,1,1,1,2,2,2] : Array ℕ)[d.val]?.getD 0
private def faceLabelsPeriod (d : Fin 24) : ℕ := (#[9,9,9,9,9,9,9,9,9,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5] : Array ℕ)[d.val]?.getD 0
private theorem faceLabels : ∀ a b : Fin 24, (face model).SameCycle a b ↔ faceID a=faceID b := indexed (p:=(face model)) (tag:=faceID) (offset:=faceLabelsOffset) (period:=faceLabelsPeriod) (by decide +kernel) (by decide +kernel)
private theorem turnOrbit (d : Fin 24) : orbit model.turn d = cell d := by
  ext e; simp only [orbit,cell,Finset.mem_filter,Finset.mem_univ,true_and]; exact labels _ _
private theorem faceOrbit (d : Fin 24) : orbit (face model) d = region d := by
  ext e; simp only [orbit,region,Finset.mem_filter,Finset.mem_univ,true_and]; exact faceLabels _ _
private theorem outer_eq : outside model=exterior := by
  change orbit (face model) 0 = exterior
  rw [faceOrbit]; decide +kernel
private theorem inner_eq : inside model=interior := by
  unfold inside orbits
  rw [outer_eq, show (orbit (face model))=region from funext faceOrbit]
  decide +kernel
private theorem vorbits : (orbits model.turn).card=10 := by
  unfold orbits; rw [show orbit model.turn = cell from funext turnOrbit]; decide +kernel
private theorem forbits : (orbits (face model)).card=4 := by
  unfold orbits; rw [show orbit (face model) = region from funext faceOrbit]; decide +kernel
private theorem degrees (d : Fin 24) : degree model d=(cell d).card := congrArg Finset.card (turnOrbit d)

theorem valid : IsPatch (boundary 1) model := by
  refine ⟨flip_laws,?_,?_,paths,?_,avpaths,?_,?_,?_,?_,?_,?_,?_⟩
  · have h : ∀ d : Fin 24, vertex d ≠ vertex (flip d) := by decide +kernel
    intro d c; exact h d ((labels _ _).1 c)
  · have h : ∀ d e : Fin 24, vertex d=vertex e → vertex (flip d)=vertex (flip e) → d=e := by decide +kernel
    intro d e c k; exact h d e ((labels _ _).1 c) ((labels _ _).1 k)
  · rw [vorbits]; decide
  · rw [vorbits,forbits]; decide
  · have h : ∀ d e : Fin 24, faceID d=faceID e → vertex d=vertex e → d=e := by decide +kernel
    intro d e c k; exact h d e ((faceLabels _ _).1 c) ((labels _ _).1 k)
  · have h : ∀ d : Fin 24, (cell d).card=3 ∨ ((cell d).card=2 ∧ ∃ e∈exterior, vertex d=vertex e) := by decide +kernel
    intro d
    rw [degrees,outer_eq]
    exact (h d).imp_right (fun ⟨h2,e,he,hv⟩ => ⟨h2,e,he,(labels _ _).2 hv⟩)
  · rw [inner_eq]; intro F h; simp only [interior,Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl <;> exact Or.inl (by decide +kernel)
  · rw [inner_eq]; decide +kernel
  · rw [inner_eq,outer_eq]; refine ⟨0,?_,{9,18,22,11,10},?_,?_,?_⟩ <;> decide +kernel
  · refine ⟨1,?_,Or.inl ?_⟩
    · rw [outer_eq]; decide
    · simp only [boundaryWord,outer_eq,degrees]; decide +kernel
end NanoconeTip
#print axioms NanoconeTip.valid
