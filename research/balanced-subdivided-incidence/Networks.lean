import OMAReductions.R_wp_1_3_2_3_conjecture_R1_H1_R1

/-! The good-pair theorem of Zaguia is available for the actual rank-bijection counts
in LeftToSolve #30430 (wispiANt). The no-gold majority order and implication to
a balanced pair come from #21546. These results have no open hypotheses. -/
namespace SubdividedOrders
open OMA.R_wp_1_3_2_3_conjecture_R1 OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1
noncomputable section
variable (P : Type) [PartialOrder P] [Fintype P]

def count (extra : List (P × P)) : ℕ := Nat.card {σ : P ≃ Fin (Fintype.card P) //
    (∀ a b : P, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}

def Gold : Prop := ∃ x y u v : P, x ≠ y ∧ u ≠ v ∧
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)], count P [p] + count P [p,q] ≤ count P []

def Balanced : Prop := by
  classical
  let ext := (Finset.univ : Finset (P ≃ Fin (Fintype.card P))).filter (fun r : P ≃ Fin (Fintype.card P) => StrictMono r)
  exact ∃ x y : P, x ≠ y ∧
    let p := ((ext.filter (fun r => r x < r y)).card:ℚ)/ext.card
    1/3 ≤ p ∧ p ≤ 2/3

theorem balanced_of_gold : Gold P → Balanced P := gold_balanced P

theorem dual_gold : Gold Pᵒᵈ → Gold P := gold_of_dual P

variable {P}
def Gate (x y : P) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x ∧
    (∀ a, a < x → a < y) ∧ ∀ a b, y < a → ¬ x < a → y < b → ¬ x < b → a ≤ b ∨ b ≤ a
private def More (x y : P) : Prop := count P [] < 2*count P [(x,y)]

private theorem forced {x y : P} (ng : ¬ Gold P) (edge : Gate x y) : More x y := by
  rcases edge with ⟨xy,yx,pred,chain⟩
  have ne : x ≠ y := fun h => xy h.le
  obtain ⟨_,_,split,_⟩ := comparison_counts P
  have tot : count P [(x,y)] + count P [(y,x)] = count P [] := split [] x y ne
  change count P [] < 2*count P [(x,y)]
  by_contra! h
  exact ng (good_pair_gold P y x yx xy pred chain (by omega : count P [] ≤ 2*count P [(y,x)]))

theorem gold_of_cycle (n : ℕ) (pos : 0<n) (v : ℕ → P) (close : v n=v 0)
    (edges : ∀ i<n, Gate (v i) (v (i+1))) : Gold P := by
  by_contra ng
  obtain ⟨irr,_,trans⟩ := no_gold_majority_order P ng
  have path (i : ℕ) (hi : i+1 ≤ n) : More (v 0) (v (i+1)) := by
    induction i with
    | zero => exact forced ng (edges 0 pos)
    | succ i ih => exact trans (ih (by omega)) (forced ng (edges (i+1) hi))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have h := path j le_rfl
  rw [close] at h
  exact irr _ h

theorem gold_of_two_gates {x y : P} (h : Gate x y) (k : Gate y x) : Gold P := by
  by_contra ng
  obtain ⟨irr,_,trans⟩ := no_gold_majority_order P ng
  exact irr x (trans (forced ng h) (forced ng k))
end
end SubdividedOrders


/-! Build one chain at each vertex, with an extra cover from its bottom to the top
of a neighboring chain. For neighboring vertices in a directed cycle, the only
possible off-chain successor is removed by the preceding bottom. Heights may
differ arbitrarily and may be zero (no interior points). -/
namespace SubdividedOrders
structure Pt {V : Type} (h : V → ℕ) (f : V → V) where
  row : V
  level : Fin (h row+2)
  deriving DecidableEq, Fintype

namespace Pt
variable {V : Type} {h : V → ℕ} {f : V → V}
private theorem equal {x y : Pt h f} (r : x.row=y.row) (s : x.level.val=y.level.val) : x=y := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      dsimp at r s
      subst c
      exact congrArg (Pt.mk a) (Fin.ext s)

instance : PartialOrder (Pt h f) where
  le x y := (x.row=y.row ∧ x.level.val ≤ y.level.val) ∨
    (x.level.val=0 ∧ y.level.val=h y.row+1 ∧ y.row=f x.row)
  le_refl x := Or.inl ⟨rfl,le_rfl⟩
  le_trans x y z p q := by
    rcases p with ⟨a,b⟩|⟨a,b,c⟩ <;> rcases q with ⟨d,e⟩|⟨d,e,g⟩
    · exact Or.inl ⟨a.trans d,b.trans e⟩
    · exact Or.inr ⟨by omega,e,g.trans (congrArg f a.symm)⟩
    · have hz := z.level.isLt
      have hEq := congrArg h d
      exact Or.inr ⟨a,by omega,d.symm.trans c⟩
    · omega
  le_antisymm x y p q := by
    rcases p with ⟨a,b⟩|⟨a,b,c⟩ <;> rcases q with ⟨d,e⟩|⟨d,e,g⟩
    · exact equal a (le_antisymm b e)
    · omega
    · omega
    · omega

def bot (i : V) : Pt h f := ⟨i,0⟩
def top (i : V) : Pt h f := ⟨i,⟨h i+1,by omega⟩⟩

private theorem below_bot {p : Pt h f} {i : V} (hb : p < bot i) : False := by
  rcases hb.le with ⟨a,b⟩|⟨_,b,_⟩
  · exact hb.ne (equal a (Nat.eq_zero_of_le_zero b))
  · change 0=h i+1 at b; omega

private theorem diff_bot {a b : V} (ne : a≠b) : ¬(bot a:Pt h f) ≤ bot b := by
  rintro (⟨q,_⟩|⟨_,q,_⟩)
  · exact ne q
  · change 0=h b+1 at q; omega

private theorem bot_own_top (i : V) : (bot i:Pt h f)<top i := by
  apply lt_of_le_of_ne (Or.inl ⟨rfl,Nat.zero_le _⟩)
  intro hEq
  have he := congrArg (fun p : Pt h f => p.level.val) hEq
  change 0=h i+1 at he; omega

theorem next_gate {v : V} (hv : f v ≠ v) :
    Gate (bot (f v):Pt h f) (bot v) := by
  refine ⟨diff_bot hv,diff_bot hv.symm,fun _ t => (below_bot t).elim,?_⟩
  have own (a : Pt h f) (p : bot v<a) (q : ¬bot (f v)<a) : v=a.row := by
    rcases p.le with ⟨s,_⟩|⟨_,s,t⟩
    · exact s
    · change a.row=f v at t
      have he := congrArg h t
      have ht : a=top (f v) := equal t (by change a.level.val=h (f v)+1; omega)
      exact (q (ht ▸ bot_own_top _)).elim
  intro a b ha hna hb hnb
  have eq := (own a ha hna).symm.trans (own b hb hnb)
  rcases le_total a.level.val b.level.val with le|le
  · exact Or.inl (Or.inl ⟨eq,le⟩)
  · exact Or.inr (Or.inl ⟨eq.symm,le⟩)
end Pt

theorem circuit_gold {V : Type} [Fintype V] (h : V → ℕ) (f : V → V)
    (walk : ℕ → V) (n : ℕ) (hn : 0<n) (hc : walk n=walk 0)
    (hs : ∀ i<n, f (walk (i+1))=walk i ∧ walk i≠walk (i+1)) : Gold (Pt h f) := by
  apply gold_of_cycle n hn (fun i => Pt.bot (walk i)) (congrArg Pt.bot hc)
  intro i hi
  obtain ⟨step,ne⟩ := hs i hi
  simpa only [step] using Pt.next_gate (h:=h) (f:=f) (v:=walk (i+1)) (step ▸ ne)

theorem circular_fence_balanced (k : ℕ) (h : ZMod (k+2) → ℕ) :
    Balanced (Pt h (fun v => v-1)) := by
  have : Fact (1 < k + 2) := ⟨by omega⟩
  apply balanced_of_gold
  apply circuit_gold h (fun v => v-1) (fun i => (i:ZMod (k+2))) (k+2) (by omega)
  · simp
  · intro i hi
    constructor
    · push_cast; ring
    · push_cast; simp
end SubdividedOrders


/-! Endpoints and private interior points of arbitrary monotone subdivisions
of the incidences of a bipartite graph. Each interval has arbitrary finite length. -/
namespace SubdividedOrders
inductive IncPoint {V E A : Type} (src : A → V) (dst : A → E) (len : A → ℕ)
  | lower (v : V)
  | upper (e : E)
  | inside (a : A) (i : Fin (len a))
  deriving DecidableEq, Fintype

namespace IncPoint
variable {V E A : Type} {src : A → V} {dst : A → E} {len : A → ℕ}
local notation "Q" => IncPoint src dst len
private def rel : Q → Q → Prop
  | lower v,lower w => v=w
  | lower v,upper e => ∃ a, src a=v ∧ dst a=e
  | lower v,inside a _ => v=src a
  | upper e,upper f => e=f
  | inside a _,upper e => dst a=e
  | inside a i,inside b j => a=b ∧ i.val≤j.val
  | _,_ => False

instance : PartialOrder (IncPoint src dst len) where
  le := rel
  le_refl x := by cases x <;> simp [rel]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp only [rel] <;> aesop (add safe (by omega))
  le_antisymm x y := by
    cases x <;> cases y <;> simp only [rel] <;> intro p q <;> try contradiction
    all_goals try {exact congrArg _ p}
    rcases p with ⟨r,s⟩
    rcases q with ⟨_,u⟩
    subst_vars
    congr 1
    exact Fin.ext (le_antisymm s u)

private theorem no_lower (v : V) (x : Q) : ¬ x < lower v := by
  rintro h
  have le := h.le
  cases x <;> change rel _ _ at le <;> simp only [rel] at le
  subst_vars
  exact h.ne rfl

private theorem no_upper (e : E) (x : Q) : ¬ upper e < x := by
  rintro h
  have le := h.le
  cases x <;> change rel _ _ at le <;> simp only [rel] at le
  subst_vars
  exact h.ne rfl

private theorem lower_lt_upper (a : A) : (lower (src a):Q) < upper (dst a) :=
  lt_of_le_of_ne (show rel _ _ from ⟨a,rfl,rfl⟩) (by simp)

private theorem above_inside {a : A} {i : Fin (len a)} {x : Q} (hx : inside a i < x) :
    x=upper (dst a) ∨ ∃ j : Fin (len a), x=inside a j := by
  have le := hx.le
  cases x with
  | lower _ => exact False.elim (show False from le)
  | upper e => exact Or.inl (congrArg upper (show dst a=e from le).symm)
  | inside b j =>
    obtain ⟨eq,_⟩ := (show a=b ∧ _ from le)
    subst b
    exact Or.inr ⟨j,rfl⟩

private theorem upper_cone {a : A} {i : Fin (len a)} {x y : Q}
    (p : inside a i < x) (q : inside a i < y) : x≤y ∨ y≤x := by
  rcases above_inside p with rfl|⟨j,rfl⟩ <;> rcases above_inside q with rfl|⟨k,rfl⟩
  · exact Or.inl le_rfl
  · exact Or.inr (show rel _ _ from rfl)
  · exact Or.inl (show rel _ _ from rfl)
  · rcases le_total j.val k.val with h|h
    · exact Or.inl (show rel _ _ from ⟨rfl,h⟩)
    · exact Or.inr (show rel _ _ from ⟨rfl,h⟩)

private def first (a : A) (h : 0<len a) : Q := inside a ⟨0,h⟩
private theorem first_lower {a : A} {h : 0<len a} {x : Q} :
    x < first a h ↔ x=lower (src a) := by
  constructor
  · intro hx
    have le := hx.le
    cases x with
    | lower v => exact congrArg lower (show v=src a from le)
    | upper e => exact False.elim (show False from le)
    | inside b j =>
      obtain ⟨eq,zero⟩ := (show b=a ∧ j.val≤0 from le)
      subst b
      have eq' : j=⟨0,h⟩ := Fin.ext (Nat.eq_zero_of_le_zero zero)
      exact (hx.ne (congrArg (inside a) eq')).elim
  · rintro rfl
    exact lt_of_le_of_ne (show rel _ _ from rfl) (by simp [first])

private theorem first_gate {a b : A} (ab : a≠b) (ha : 0<len a) (hb : 0<len b)
    (hs : src a=src b) : Gate (first a ha:Q) (first b hb) := by
  refine ⟨fun h => ab (show a=b ∧ _ from h).1,fun h => ab (show b=a ∧ _ from h).1.symm,?_,?_⟩
  · intro x hx
    apply first_lower.mpr
    rw [first_lower.mp hx, hs]
  · intro x y p _ q _
    exact upper_cone p q

theorem branching_long [Fintype V] [Fintype E] [Fintype A] {a b : A}
    (ab : a≠b) (ha : 0<len a) (hb : 0<len b) (hs : src a=src b) :
    Gold (IncPoint src dst len) :=
  gold_of_two_gates (first_gate ab ha hb hs) (first_gate ab.symm hb ha hs.symm)

/-- At most one other incidence terminates at the same maximum. -/
def Thin (dst : A → E) (a : A) :=
  ∀ t u, dst t=dst a → dst u=dst a → t≠a → u≠a → t=u

private def onLower (t : A) (x : Q) := x=lower (src t) ∨ ∃ i, x=inside t i

private theorem private_arm {a b : A} (hs : src a=src b) (ha : len a=0)
    {x : Q} (hx : x<upper (dst a)) (hy : ¬x<upper (dst b)) :
    ∃ t, dst t=dst a ∧ t≠a ∧ onLower t x := by
  have le := hx.le
  cases x with
  | lower v =>
    obtain ⟨t,ht,hd⟩ := (show ∃ t,src t=v ∧ dst t=dst a from le)
    refine ⟨t,hd,?_,Or.inl (congrArg lower ht.symm)⟩
    rintro rfl
    exact hy (ht ▸ hs ▸ lower_lt_upper b)
  | upper e => exact (no_upper e _ hx).elim
  | inside t i =>
    refine ⟨t,(show dst t=dst a from le),?_,Or.inr ⟨i,rfl⟩⟩
    rintro rfl
    have := i.isLt
    omega

private theorem onLower_comparable {t : A} {x y : Q} (hx : onLower t x) (hy : onLower t y) : x≤y ∨ y≤x := by
  rcases hx with rfl|⟨i,rfl⟩ <;> rcases hy with rfl|⟨j,rfl⟩
  · exact Or.inl le_rfl
  · exact Or.inl (show rel _ _ from rfl)
  · exact Or.inr (show rel _ _ from rfl)
  · rcases le_total i.val j.val with h|h
    · exact Or.inl (show rel _ _ from ⟨rfl,h⟩)
    · exact Or.inr (show rel _ _ from ⟨rfl,h⟩)

private theorem short_gate {a b : A} (ab : dst a≠dst b) (ha : len a=0) (hs : src a=src b)
    (thin : Thin dst a) : Gate (P:=Qᵒᵈ) (upper (dst b)) (upper (dst a)) := by
  refine ⟨fun h => ab (show dst a=dst b from h),fun h => ab (show dst b=dst a from h).symm,?_,?_⟩
  · intro x h
    exact (no_upper _ _ h).elim
  · intro x y ha₁ hb₁ ha₂ hb₂
    obtain ⟨t,ht,tn,xt⟩ := private_arm hs ha ha₁ hb₁
    obtain ⟨u,hu,un,yu⟩ := private_arm hs ha ha₂ hb₂
    obtain rfl := thin t u ht hu tn un
    exact (onLower_comparable xt yu).symm

theorem branching_short [Fintype V] [Fintype E] [Fintype A] {a b : A}
    (ab : dst a≠dst b) (ha : len a=0) (hb : len b=0) (hs : src a=src b)
    (ta : Thin dst a) (tb : Thin dst b) : Gold (IncPoint src dst len) :=
  dual_gold _ (gold_of_two_gates (short_gate ab ha hs ta) (short_gate ab.symm hb hs.symm tb))

/-- Arbitrary, independent subdivisions at a minimum with three distinct
maximal neighbors, each of whom has at most two incoming incidences. -/
theorem branching_gold [Fintype V] [Fintype E] [Fintype A] {a b c : A}
    (h₁ : src a=src b) (h₂ : src a=src c) (d₁ : dst a≠dst b) (d₂ : dst a≠dst c)
    (d₃ : dst b≠dst c) (ta : Thin dst a) (tb : Thin dst b) (tc : Thin dst c) :
    Gold (IncPoint src dst len) := by
  have ab : a≠b := fun h => d₁ (congrArg dst h)
  have ac : a≠c := fun h => d₂ (congrArg dst h)
  have bc : b≠c := fun h => d₃ (congrArg dst h)
  have h₃ := h₁.symm.trans h₂
  rcases Nat.eq_zero_or_pos (len a) with za|za <;> rcases Nat.eq_zero_or_pos (len b) with zb|zb <;>
    rcases Nat.eq_zero_or_pos (len c) with zc|zc
  all_goals first | exact branching_short d₁ za zb h₁ ta tb | exact branching_short d₂ za zc h₂ ta tc |
    exact branching_short d₃ zb zc h₃ tb tc | exact branching_long ab za zb h₁ |
    exact branching_long ac za zc h₂ | exact branching_long bc zb zc h₃


end IncPoint
end SubdividedOrders

namespace SubdividedOrders
open IncPoint
/-- A local degree-three branch suffices even when the graph away from it is arbitrary. -/
theorem branching_balanced {V E A : Type} [Fintype V] [Fintype E] [Fintype A]
    {src : A → V} {dst : A → E} (len : A → ℕ) {a b c : A}
    (h₁ : src a=src b) (h₂ : src a=src c) (d₁ : dst a≠dst b) (d₂ : dst a≠dst c)
    (d₃ : dst b≠dst c) (ta : Thin dst a) (tb : Thin dst b) (tc : Thin dst c) :
    Balanced (IncPoint src dst len) := balanced_of_gold _ (branching_gold h₁ h₂ d₁ d₂ d₃ ta tb tc)
end SubdividedOrders
namespace SubdividedOrders
/-- Every point in a finite family has a one-sided good-pair test coming from another point. -/
theorem incoming_gold {P I : Type} [PartialOrder P] [Fintype P] [Finite I] [Nonempty I]
    (v : I → P) (h : ∀ i, ∃ j, Gate (v j) (v i)) : Gold P := by
  classical
  choose f hf using h
  let w (n : ℕ) := f^[n] (Classical.arbitrary I)
  have step (n : ℕ) : Gate (v (w (n+1))) (v (w n)) := by
    simpa only [w,Function.iterate_succ_apply'] using hf (w n)
  obtain ⟨a,b,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite w
  have close (a b : ℕ) (hl : a<b) (eq : w a=w b) : Gold P := by
    apply gold_of_cycle (b-a) (by omega) (fun i => v (w (b-i)))
    · simp [Nat.sub_sub_self hl.le, eq]
    · intro i hi
      have d : b-i=(b-(i+1))+1 := by omega
      simpa only [←d] using step (b-(i+1))
  rcases lt_or_gt_of_ne hn with lt|gt
  · exact close a b lt he
  · exact close b a gt he.symm

namespace IncPoint
variable {V E A : Type} {src : A → V} {dst : A → E} {len : A → ℕ}
local notation "Q" => IncPoint src dst len
private def onUpper (t : A) (x : Q) := x=upper (dst t) ∨ ∃ i, x=inside t i
private theorem onUpper_comparable {t : A} {x y : Q} (hx : onUpper t x) (hy : onUpper t y) : x≤y ∨ y≤x := by
  rcases hx with rfl|⟨i,rfl⟩ <;> rcases hy with rfl|⟨j,rfl⟩
  · exact Or.inl le_rfl
  · exact Or.inr (show rel _ _ from rfl)
  · exact Or.inl (show rel _ _ from rfl)
  · rcases le_total i.val j.val with h|h
    · exact Or.inl (show rel _ _ from ⟨rfl,h⟩)
    · exact Or.inr (show rel _ _ from ⟨rfl,h⟩)

private theorem shared_gate {a b c : A} (hn : src b≠src a) (target : dst a=dst b)
    (other : ∀ d, src d=src a → d=a ∨ d=c) (short : len a=0) :
    Gate (lower (src b):Q) (lower (src a)) := by
  have own (x : Q) (p : lower (src a)<x) (q : ¬lower (src b)<x) : onUpper c x := by
    have le := p.le
    cases x with
    | lower w => exact (no_lower _ _ p).elim
    | upper e =>
      obtain ⟨d,hs,ht⟩ := (show ∃ d, src d=src a ∧ dst d=e from le)
      rcases other d hs with rfl|rfl
      · exact (q (show (lower (src b):Q)<upper e by rw [←ht,target];exact lower_lt_upper b)).elim
      · exact Or.inl (congrArg upper ht.symm)
    | inside d i =>
      rcases other d (show src a=src d from le).symm with rfl|rfl
      · have := i.isLt
        omega
      · exact Or.inr ⟨i,rfl⟩
  refine ⟨hn,hn.symm,fun _ hx => (no_lower _ _ hx).elim,?_⟩
  intro x y hx hy hx' hy'
  exact onUpper_comparable (own x hx hy) (own y hx' hy')

/-- Every lower vertex has two arms, and their far endpoints are each shared
with a second lower vertex. There is no restriction on upper degrees. -/
theorem network_gold [Fintype A] [Fintype V] [Fintype E] [Nonempty V]
    (len : A → ℕ)
    (two : ∀ v, ∃ a c, a≠c ∧ src a=v ∧ src c=v ∧ ∀ d, src d=v → d=a ∨ d=c)
    (nearby : ∀ a, ∃ b, src b≠src a ∧ dst b=dst a) : Gold (IncPoint src dst len) := by
  classical
  by_contra ng
  apply ng (incoming_gold (fun v => (lower v:IncPoint src dst len)) ?_)
  intro v
  obtain ⟨a,c,ne,ha,hc,all⟩ := two v
  rcases Nat.eq_zero_or_pos (len a) with za|long_a
  · obtain ⟨b,hb,be⟩ := nearby a
    exact ⟨src b, ha ▸ shared_gate hb be.symm (fun d hd => all d (hd.trans ha)) za⟩
  rcases Nat.eq_zero_or_pos (len c) with zc|long_c
  · obtain ⟨b,hb,be⟩ := nearby c
    exact ⟨src b, hc ▸ shared_gate hb be.symm (fun d hd => (all d (hd.trans hc)).symm) zc⟩
  exact (ng (branching_long ne long_a long_c (ha.trans hc.symm))).elim
end IncPoint
end SubdividedOrders

namespace SubdividedOrders
/-- The two independently subdivided arms at minimum v terminate at maxima v and v+1. -/
def cyclicMax {k : ℕ} (a : ZMod (k+2) × Bool) := if a.2 then a.1+1 else a.1

/-- Circular fences with k+2 minima and k+2 maxima, with independently chosen
numbers of interior points on every one of the 2(k+2) directed arms. -/
theorem all_cyclic_fences (k : ℕ) (len : ZMod (k+2) × Bool → ℕ) :
    Balanced (IncPoint Prod.fst cyclicMax len) := by
  classical
  have : Fact (1 < k+2) := ⟨by omega⟩
  apply balanced_of_gold
  apply IncPoint.network_gold
  · intro v
    refine ⟨(v,false),(v,true),by simp,rfl,rfl,?_⟩
    rintro ⟨u,b⟩ rfl
    cases b <;> simp
  · rintro ⟨i,b⟩
    cases b with
    | false => exact ⟨(i-1,true),by simp,by simp [cyclicMax]⟩
    | true => exact ⟨(i+1,false),by simp,by simp [cyclicMax]⟩

/-- In the one-minimum one-maximum Hasse cycle both arms have interior points. -/
theorem one_peak_fence (len : Bool → ℕ) (lo : 0 < len false) (hi : 0 < len true) :
    Balanced (IncPoint (fun _ : Bool => PUnit.unit) (fun _ : Bool => PUnit.unit) len) :=
  balanced_of_gold _ (IncPoint.branching_long (by decide : false≠true) lo hi rfl)
end SubdividedOrders

namespace SubdividedOrders.IncPoint
variable {V E A : Type} {src : A → V} {dst : A → E} {len : A → ℕ}
local notation "Q" => IncPoint src dst len
/-- Each pair of incident endpoints has at most one original cover. -/
def SimpleInc (src : A → V) (dst : A → E) := ∀ a b, src a=src b → dst a=dst b → a=b

private theorem exits {v : V} {x : Q} (hx : lower v < x) : ∃ a, src a=v ∧ onUpper a x := by
  have le := hx.le
  cases x with
  | lower w => exact (no_lower _ _ hx).elim
  | upper e =>
    obtain ⟨a,hs,hd⟩ := (show ∃ a, src a=v ∧ dst a=e from le)
    exact ⟨a,hs,Or.inl (congrArg upper hd.symm)⟩
  | inside a i => exact ⟨a,(show v=src a from le).symm,Or.inr ⟨i,rfl⟩⟩

private theorem one_gate {v w : V} (ne : w≠v)
    (unique : ∀ a b, src a=v → src b=v → a=b) : Gate (lower w:Q) (lower v) := by
  refine ⟨ne,ne.symm,fun _ hx => (no_lower _ _ hx).elim,?_⟩
  intro x y h _ h' _
  obtain ⟨a,ha,own⟩ := exits h
  obtain ⟨b,hb,own'⟩ := exits h'
  obtain rfl := unique a b ha hb
  exact onUpper_comparable own own'

private theorem private_short_lower {a : A} (no_other : ∀ b, dst b=dst a → b=a)
    (zero : len a=0) {x : Q} : x<upper (dst a) ↔ x=lower (src a) := by
  constructor
  · intro hx
    have le := hx.le
    cases x with
    | lower v =>
      obtain ⟨b,hs,ht⟩ := (show ∃ b, src b=v ∧ dst b=dst a from le)
      obtain rfl := no_other b ht
      exact congrArg lower hs.symm
    | upper _ => exact (no_upper _ _ hx).elim
    | inside b i =>
      obtain rfl := no_other b (show dst b=dst a from le)
      have hh := i.isLt
      omega
  · rintro rfl
    exact lower_lt_upper a

private theorem lost_short [Fintype A] [Fintype V] [Fintype E]
    {a c : A} (ne : a≠c) (hs : src a=src c) (simple : SimpleInc src dst)
    (zero : len a=0) (positive : 0<len c) (priv : ∀ b, dst b=dst a → b=a) : Gold Q := by
  have diff : dst a≠dst c := fun ht => ne (simple a c hs ht)
  have noLE : ¬(upper (dst a):Q) ≤ first c positive := fun h => (show False from h)
  have noLE' : ¬(first c positive:Q) ≤ upper (dst a) := fun h => diff (show dst c=dst a from h).symm
  apply gold_of_two_gates (x:=(upper (dst a):Q)) (y:=first c positive)
  · refine ⟨noLE,noLE',?_,?_⟩
    · intro x hx
      apply first_lower.mpr
      rw [(private_short_lower priv zero).mp hx,hs]
    · intro x y hx _ hy _
      exact upper_cone hx hy
  · refine ⟨noLE',noLE,?_,?_⟩
    · intro x hx
      apply (private_short_lower priv zero).mpr
      rw [first_lower.mp hx,hs]
    · intro x y hx _ _ _
      exact (no_upper _ _ hx).elim

private theorem mixed_arm [Fintype A] [Fintype V] [Fintype E] {a c : A}
    (ne : a≠c) (hs : src a=src c) (simple : SimpleInc src dst)
    (zero : len a=0) (positive : 0<len c) (all : ∀ d, src d=src a → d=a ∨ d=c) :
    Gold Q ∨ ∃ u, Gate (lower u:Q) (lower (src a)) := by
  classical
  by_cases share : ∃ b, dst b=dst a ∧ src b≠src a
  · obtain ⟨b,ht,hn⟩ := share
    exact Or.inr ⟨src b,shared_gate hn ht.symm all zero⟩
  · left
    apply lost_short ne hs simple zero positive
    intro b h
    apply simple b a _ h
    by_contra ne
    exact share ⟨b,h,ne⟩

private theorem station [Fintype A] [Fintype V] [Fintype E] (v : V)
    (simple : SimpleInc src dst) (thin : ∀ a, Thin dst a)
    (alternatives : Nontrivial V ∨ Nontrivial A) : Gold Q ∨ ∃ u, Gate (lower u:Q) (lower v) := by
  classical
  by_cases two : ∃ a c, src a=v ∧ src c=v ∧ a≠c
  · obtain ⟨a,c,ha,hc,ne⟩ := two
    have hs := ha.trans hc.symm
    have ds : dst a≠dst c := fun ht => ne (simple a c hs ht)
    by_cases third : ∃ d, src d=v ∧ d≠a ∧ d≠c
    · obtain ⟨d,hd,hod,hcd⟩ := third
      have hda := hd.trans ha.symm
      have hdc := hd.trans hc.symm
      exact Or.inl (branching_gold hda hdc (fun ht => hod (simple d a hda ht))
        (fun ht => hcd (simple d c hdc ht)) ds (thin _) (thin _) (thin _))
    have all (d : A) (hd : src d=v) : d=a ∨ d=c := by
      by_contra! bad
      exact third ⟨d,hd,bad⟩
    rcases Nat.eq_zero_or_pos (len a) with za|pa <;> rcases Nat.eq_zero_or_pos (len c) with zc|pc
    · exact Or.inl (branching_short ds za zc hs (thin _) (thin _))
    · exact ha ▸ mixed_arm ne hs simple za pc (fun d hd => all d (hd.trans ha))
    · exact hc ▸ mixed_arm ne.symm hs.symm simple zc pa (fun d hd => (all d (hd.trans hc)).symm)
    · exact Or.inl (branching_long ne pa pc hs)
  · have unique (a b : A) (ha : src a=v) (hb : src b=v) : a=b := by
      by_contra n
      exact two ⟨a,b,ha,hb,n⟩
    have hn : Nontrivial V := by
      rcases alternatives with h|h
      · exact h
      · by_contra! s
        have : Subsingleton V := by simpa using s
        obtain ⟨a,b,hn⟩ := h.exists_pair_ne
        exact hn (unique a b (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    obtain ⟨w,hw⟩ := exists_ne v
    exact Or.inr ⟨w,one_gate hw unique⟩

/-- Full subdivision theorem in the incidence model, with a Gold certificate. -/
theorem subdivision_gold [Fintype A] [Fintype V] [Fintype E] [Nonempty V]
    (len : A → ℕ) (simple : SimpleInc src dst) (thin : ∀ a, Thin dst a)
    (alternatives : Nontrivial V ∨ Nontrivial A) : Gold (IncPoint src dst len) := by
  classical
  by_contra ng
  apply ng (incoming_gold (fun v => (lower v:IncPoint src dst len)) ?_)
  intro v
  rcases station v simple thin alternatives with gold|edge
  · exact (ng gold).elim
  · exact edge
end SubdividedOrders.IncPoint

namespace SubdividedOrders.IncPoint
variable {V E A : Type} {src : A → V} {dst : A → E} {len : A → ℕ}
local notation "Q" => IncPoint src dst len

private theorem comparable_if_single [Subsingleton V] [Subsingleton A]
    (onto : Function.Surjective dst) (x y : Q) : x≤y ∨ y≤x := by
  have : Subsingleton E := onto.subsingleton
  have low (v : V) (e : E) : (lower v:Q)≤upper e := by
    obtain ⟨a,ha⟩ := onto e
    exact (show rel _ _ from ⟨a,Subsingleton.elim _ _,ha⟩)
  cases x with
  | lower v =>
    cases y with
    | lower w => exact Or.inl (show rel _ _ from Subsingleton.elim _ _)
    | upper e => exact Or.inl (low v e)
    | inside a j => exact Or.inl (show rel _ _ from Subsingleton.elim _ _)
  | upper e =>
    cases y with
    | lower v => exact Or.inr (low v e)
    | upper f => exact Or.inl (show rel _ _ from Subsingleton.elim _ _)
    | inside a j => exact Or.inr (show rel _ _ from Subsingleton.elim _ _)
  | inside a i =>
    cases y with
    | lower v => exact Or.inr (show rel _ _ from Subsingleton.elim _ _)
    | upper f => exact Or.inl (show rel _ _ from Subsingleton.elim _ _)
    | inside b j =>
      rcases le_total i.val j.val with h|h
      · exact Or.inl (show rel _ _ from ⟨Subsingleton.elim _ _,h⟩)
      · exact Or.inr (show rel _ _ from ⟨Subsingleton.elim _ _,h⟩)

/-- A finite height-two incidence poset has arbitrary finite vertex sets V and E,
and one incidence a for each original strict comparison from src a to dst a.
Place isolated original points in V, so every e in E is incident (onto). Each
maximum covers at most two minima (thin). Replace each incidence by a fresh
chain with len a interior points. Every such nonchain has a balanced pair. -/
theorem subdivision_balanced [Fintype V] [Fintype E] [Fintype A]
    (len : A → ℕ) (simple : SimpleInc src dst) (thin : ∀ a, Thin dst a)
    (onto : Function.Surjective dst)
    (nonchain : ∃ x y : IncPoint src dst len, ¬ x≤y ∧ ¬ y≤x) : Balanced (IncPoint src dst len) := by
  classical
  obtain ⟨x,y,xy,yx⟩ := nonchain
  have : Nonempty V := by
    cases x with
    | lower v => exact ⟨v⟩
    | inside a i => exact ⟨src a⟩
    | upper e => obtain ⟨a,_⟩ := onto e; exact ⟨src a⟩
  apply balanced_of_gold _ (subdivision_gold len simple thin ?_)
  by_contra! small
  obtain ⟨(v : Subsingleton V),(a : Subsingleton A)⟩ := small
  rcases comparable_if_single onto x y with c|c
  · exact xy c
  · exact yx c
end SubdividedOrders.IncPoint

namespace SubdividedOrders
open Classical
/-- Original lower points, with isolated points assigned to this side. -/
abbrev MinSide (P : Type) [PartialOrder P] := {x : P // ∀ y, ¬ y < x}
abbrev TopSide (P : Type) [PartialOrder P] := {x : P // ∃ y, y < x}
abbrev OriginalEdge (P : Type) [PartialOrder P] := {a : P × P // a.1 < a.2}

def HeightTwo (P : Type) [PartialOrder P] := ∀ ⦃x y z : P⦄, x < y → y < z → False

def lowerEnd {P : Type} [PartialOrder P] (h : HeightTwo P) (a : OriginalEdge P) : MinSide P :=
  ⟨a.1.1,fun _ hy => h hy a.2⟩
def upperEnd {P : Type} [PartialOrder P] (a : OriginalEdge P) : TopSide P :=
  ⟨a.1.2,⟨a.1.1,a.2⟩⟩

/-- Replace each strict comparison (necessarily a cover) of the original
height-at-most-two poset by a chain having the indicated number of interior points. -/
abbrev CoverSubdivision {P : Type} [PartialOrder P] (h : HeightTwo P) (len : OriginalEdge P → ℕ) :=
  IncPoint (lowerEnd h) upperEnd len

/-- The balanced-pair conclusion for subdivisions of an arbitrary finite poset
of height at most two when each element covers at most two elements. -/
theorem balanced_cover_subdivision (P : Type) [PartialOrder P] [Fintype P] (h : HeightTwo P)
    (maxTwo : ∀ u x y z : P, x ⋖ u → y ⋖ u → z ⋖ u → x=y ∨ x=z ∨ y=z)
    (len : OriginalEdge P → ℕ)
    (nonchain : ∃ x y : CoverSubdivision h len, ¬ x≤y ∧ ¬ y≤x) :
    Balanced (CoverSubdivision h len) := by
  classical
  have simple : IncPoint.SimpleInc (lowerEnd h) (@upperEnd P _) := by
    intro a b lo hi
    exact Subtype.ext (Prod.ext (congrArg Subtype.val lo) (congrArg Subtype.val hi))
  have cover (a : OriginalEdge P) : a.val.1 ⋖ a.val.2 := ⟨a.2, fun _ hx hy => h hx hy⟩
  have thin (a : OriginalEdge P) : IncPoint.Thin upperEnd a := by
    intro t u ht hu nt nu
    have et : t.1.2=a.1.2 := congrArg Subtype.val ht
    have eu : u.1.2=a.1.2 := congrArg Subtype.val hu
    have three := maxTwo a.1.2 t.1.1 u.1.1 a.1.1 (et ▸ cover t) (eu ▸ cover u) (cover a)
    rcases three with tu|ta|ua
    · exact Subtype.ext (Prod.ext tu (et.trans eu.symm))
    · exact (nt (Subtype.ext (Prod.ext ta et))).elim
    · exact (nu (Subtype.ext (Prod.ext ua eu))).elim
  have onto : Function.Surjective (@upperEnd P _) := by
    rintro ⟨e,v,hv⟩
    exact ⟨⟨(v,e),hv⟩,rfl⟩
  exact IncPoint.subdivision_balanced len simple thin onto nonchain
end SubdividedOrders
