import OMAStatements.S_oeis_a197988
/-!
STATUS: PARTIAL. The rotation argument of the written A197988 proof, on the
actual registered map darts. The free action on connected orientable-map darts
is classical. Source: OEIS A197988, Brinkmann and Van Cleemput (2011).
-/
namespace NanoconeRotation
open OMA.S_oeis_a197988 Equiv
variable {w : List ℕ} {M : MapData} {h : Perm (Fin M.size)}

private theorem at_comm {α : Type*} {h f : Perm α} (c : Commute h f) (d : α) :
    h (f d) = f (h d) := DFunLike.congr_fun c.eq d

theorem dart_faithful (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    {d : Fin M.size} (hd : h d = d) : h = 1 := by
  apply Equiv.ext
  intro e
  change h e = e
  obtain ⟨_,_,_,paths,_⟩ := hp
  induction paths d e with
  | refl => exact hd
  | tail _ adj ih =>
    rcases adj with ⟨t, rfl⟩ | rfl
    · rw [at_comm (ct.zpow_right t), ih]
    · rw [at_comm cf, ih]

def pentagons (M : MapData) := (inside M).filter (fun F => F.card = 5)
def rim (M : MapData) (F : Finset (Fin M.size)) := ∃ d ∈ outside M, M.flip d ∈ F

private theorem orbit_image {α : Type*} [Fintype α] [DecidableEq α] {f h : Perm α}
    (hc : Commute h f) (d : α) [DecidableRel f.SameCycle] :
    (Finset.univ.filter (f.SameCycle d)).image h = Finset.univ.filter (f.SameCycle (h d)) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (at_comm (hc.zpow_right t) d).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(f^t) d, ⟨t,rfl⟩, at_comm (hc.zpow_right t) d⟩

theorem pentagon_image (cf : Commute h M.flip) (ct : Commute h M.turn)
    (co : (outside M).image h = outside M) {F} (hf : F ∈ pentagons M) :
    F.image h ∈ pentagons M := by
  classical
  rcases Finset.mem_filter.mp hf with ⟨hin,hsize⟩
  rcases Finset.mem_erase.mp hin with ⟨hne,hface⟩
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hface
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,?_⟩, ?_⟩
  · intro he
    exact hne ((Finset.image_injective h.injective) (he.trans co.symm))
  · refine Finset.mem_image.mpr ⟨h d,Finset.mem_univ _,?_⟩
    exact (orbit_image (ct.mul_right cf) d).symm
  · rwa [Finset.card_image_of_injective _ h.injective]

private theorem three_apply (ord : h ^ 3 = 1) (x : Fin M.size) : h (h (h x)) = x := by
  simpa [pow_succ, Perm.mul_apply] using DFunLike.congr_fun ord x

private theorem triple_image (ord : h ^ 3 = 1) (s : Finset (Fin M.size)) :
    ((s.image h).image h).image h = s := by
  simp only [Finset.image_image, Function.comp_def, three_apply ord, Finset.image_id'] 

theorem moves_five (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    (ord : h ^ 3 = 1) (hne : h ≠ 1) {s : Finset (Fin M.size)} (hs : s.card = 5) :
    s.image h ≠ s := by
  classical
  intro he
  have preserve (x : Fin M.size) : h x ∈ s ↔ x ∈ s := by
    conv_lhs => rw [← he]
    simp
  let g := h.subtypePerm preserve
  have hg : g ^ 3 ^ 1 = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact three_apply ord x.val
  have hc : ¬ 3 ∣ Fintype.card s := by simp [hs]
  obtain ⟨x,hx⟩ := Equiv.Perm.exists_fixed_point_of_prime hc hg
  exact hne (dart_faithful hp cf ct (congrArg Subtype.val hx))

theorem single_pentagon_orbit (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    (co : (outside M).image h = outside M) (ord : h ^ 3 = 1) (hn : h ≠ 1)
    {F} (hf : F ∈ pentagons M) :
    pentagons M = {F, F.image h, (F.image h).image h} := by
  classical
  have hf' := pentagon_image cf ct co hf
  have hf'' := pentagon_image cf ct co hf'
  have x := moves_five hp cf ct ord hn (Finset.mem_filter.mp hf).2
  have y := moves_five hp cf ct ord hn (Finset.mem_filter.mp hf').2
  have z : (F.image h).image h ≠ F := by
    intro bad
    exact x ((congrArg (Finset.image h) bad).symm.trans (triple_image ord F))
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hc,_⟩ := hp
    change (pentagons M).card = 3 at hc
    simp [hc,x.symm,y.symm,z.symm]

theorem every_pentagon_on_rim (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    (co : (outside M).image h = outside M) (ord : h ^ 3 = 1) (hn : h ≠ 1) :
    ∀ F ∈ pentagons M, rim M F := by
  classical
  have transport {F} (H : rim M F) : rim M (F.image h) := by
    obtain ⟨d,hd,he⟩ := H
    refine ⟨h d,co ▸ Finset.mem_image_of_mem h hd,?_⟩
    rw [←at_comm cf]
    exact Finset.mem_image_of_mem h he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨d,hd,F,hF,h5,he⟩,_⟩ := (show IsPatch w M from hp)
  have start : rim M F := ⟨d,hd,he⟩
  rw [single_pentagon_orbit hp cf ct co ord hn (Finset.mem_filter.mpr ⟨hF,h5⟩)]
  simpa using And.intro start (And.intro (transport start) (transport (transport start)))

private theorem orbit_eq {k} {p : Perm (Fin k)} {x y} (h : p.SameCycle x y) :
    orbit p x = orbit p y := by
  ext z
  simp only [orbit,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨h.symm.trans, h.trans⟩

private theorem isCycleOn_orbit {k} (p : Perm (Fin k)) (x) :
    p.IsCycleOn (orbit p x) := by
  have mem (u) : u ∈ orbit p x ↔ p.SameCycle x u := by simp [orbit]
  refine ⟨⟨fun u hu => (mem _).2 <| (mem _).1 hu |>.apply_right,
    p.injective.injOn,?_⟩, fun a ha b hb => ((mem _).1 ha).symm.trans ((mem _).1 hb)⟩
  intro y hy
  exact ⟨p.symm y,(mem _).2 <| ((mem _).1 hy).symm_apply_right,p.apply_symm_apply y⟩

private theorem side_length (n : ℕ) : (side n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [side,List.replicate_succ,Nat.mul_succ] at ih ⊢
    omega

theorem outside_length {n} (hp : IsPatch (boundary n) M) :
    (outside M).card = 3*(2*n+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,_,hd⟩ := hp
  rcases hd with e|e <;>
    have := congrArg List.length e <;>
    simp [boundaryWord, boundary,side_length] at this <;> omega

/-- A one- or two-side exterior shift on one dart forces a genuine order-three
action on the whole map. The anchor may be any exterior dart. -/
theorem rotation_of_shift {n t} (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ht : t=1 ∨ t=2)
    {d} (hd : d ∈ outside M) (move : h d = ((face M) ^ ((2*n+1)*t)) d) :
    (outside M).image h = outside M ∧ h^3 = 1 ∧ h ≠ 1 := by
  let p := face M
  let a := (2*n+1)*t
  have comm : Commute h p := ct.mul_right cf
  have source : outside M = orbit p d := orbit_eq (Finset.mem_filter.mp hd).2
  have same : p.SameCycle d (h d) := move ▸ Perm.SameCycle.rfl.pow_right
  have step (j : ℕ) : (h^j) d = (p^(a*j)) d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, at_comm (comm.pow_right _), move,Nat.mul_succ, pow_add]
      rfl
  have cyc : p.IsCycleOn (outside M) := by rw [source]; exact isCycleOn_orbit p d
  refine ⟨?_,?_,?_⟩
  · rw [source]
    exact (orbit_image comm d).trans (orbit_eq same).symm
  · apply dart_faithful hp (cf.pow_left 3) (ct.pow_left 3)
    rw [step]
    apply (cyc.pow_apply_eq hd).2
    rw [outside_length hp]
    exact ⟨t,by dsimp [a]; ring⟩
  · intro he
    have eqn : (p^a) d = d := move.symm.trans (by simp [he])
    have divides := (cyc.pow_apply_eq hd).1 eqn
    rw [outside_length hp] at divides
    have how := Nat.le_of_dvd (show 0<a by dsimp [a]; rcases ht with rfl|rfl <;> omega) divides
    dsimp [a] at how
    rcases ht with rfl|rfl <;> omega

theorem rim_of_side_shift {n t} (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ht : t=1 ∨ t=2)
    {d} (hd : d ∈ outside M) (move : h d = ((face M) ^ ((2*n+1)*t)) d) :
    ∀ F ∈ pentagons M, rim M F := by
  obtain ⟨co,ord,hn⟩ := rotation_of_shift hp cf ct ht hd move
  exact every_pentagon_on_rim hp cf ct co ord hn
/-- The physical dart quotient by the cyclic rotation. -/
abbrev DartOrbits {k : ℕ} (g : Perm (Fin k)) := Quotient (Perm.SameCycle.setoid g)

def project {k : ℕ} (g : Perm (Fin k)) (d : Fin k) : DartOrbits g :=
  Quotient.mk _ d

private theorem map_related {k} {f g : Perm (Fin k)} (c : Commute f g) {x y}
    (xy : g.SameCycle x y) : g.SameCycle (f x) (f y) := by
  obtain ⟨j,rfl⟩ := xy
  exact ⟨j,(at_comm (c.zpow_right j) x).symm⟩

/-- Every map permutation commuting with the rotation descends, in particular
flip, turn and their product. -/
def descend {k : ℕ} {f g : Perm (Fin k)} (c : Commute f g) : Perm (DartOrbits g) where
  toFun := Quotient.map f (fun _ _ H => map_related c H)
  invFun := Quotient.map (f⁻¹ : Perm _) (fun _ _ H => map_related c.inv_left H)
  left_inv := by rintro ⟨x⟩; exact congrArg (project g) (f.symm_apply_apply x)
  right_inv := by rintro ⟨x⟩; exact congrArg (project g) (f.apply_symm_apply x)

theorem quotient_face (cf : Commute h M.flip) (ct : Commute h M.turn) :
    descend (ct.mul_right cf).symm = descend ct.symm * descend cf.symm := by
  apply Equiv.ext
  rintro ⟨x⟩
  rfl

theorem dart_fiber {k} {g : Perm (Fin k)} (ord : g^3=1) (x y : Fin k) :
    project g x = project g y ↔ y=x ∨ y=g x ∨ y=g (g x) := by
  constructor
  · intro e
    have sc : g.SameCycle x y := Quotient.exact e
    obtain ⟨j,hj,rfl⟩ := sc.exists_pow_eq'
    have H := Nat.le_of_dvd (by decide : 0<3) (orderOf_dvd_of_pow_eq_one ord)
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [pow_two,Perm.mul_apply]
  · rintro (rfl|rfl|rfl)
    · rfl
    · exact Quotient.sound Perm.SameCycle.rfl.apply_right
    · exact Quotient.sound Perm.SameCycle.rfl.apply_right.apply_right

private theorem disjoint_orbits {k} {g : Perm (Fin k)} {F G : Finset (Fin k)}
    (hf : F ∈ orbits g) (hg : G ∈ orbits g) (ne : F ≠ G) : Disjoint F G := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hg
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact ne (orbit_eq ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm))

/-- Passing to the quotient identifies the three pentagons with one another
but does not identify any two distinct darts within an individual pentagon. -/
theorem pentagon_quotient_inj (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    (co : (outside M).image h = outside M) (ord : h ^ 3 = 1) (hn : h ≠ 1)
    {F} (hf : F ∈ pentagons M) : Set.InjOn (project h) F := by
  classical
  have face_of {G} (hg : G ∈ pentagons M) : G ∈ orbits (face M) :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hg).1).2
  have one := pentagon_image cf ct co hf
  have two := pentagon_image cf ct co one
  have ne := moves_five hp cf ct ord hn (Finset.mem_filter.mp hf).2
  have ne' : (F.image h).image h ≠ F := by
    intro H
    exact ne ((congrArg (Finset.image h) H).symm.trans (triple_image ord F))
  intro x hx y hy eqn
  rcases (dart_fiber ord x y).1 eqn with rfl|rfl|rfl
  · rfl
  · exact False.elim (Finset.disjoint_left.mp (disjoint_orbits (face_of hf) (face_of one) ne.symm)
      hy (Finset.mem_image_of_mem h hx))
  · exact False.elim (Finset.disjoint_left.mp (disjoint_orbits (face_of hf) (face_of two) ne'.symm)
      hy (Finset.mem_image_of_mem h (Finset.mem_image_of_mem h hx)))

noncomputable section
open Classical in
theorem one_quotient_pentagon (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    (co : (outside M).image h = outside M) (ord : h ^ 3 = 1) (hn : h ≠ 1) :
    ∃ P : Finset (DartOrbits h), P.card = 5 ∧
       (pentagons M).image (Finset.image (project h)) = {P} := by
  classical
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,F,hF,h5,_⟩,_⟩ := (show IsPatch w M from hp)
  have hf : F ∈ pentagons M := Finset.mem_filter.mpr ⟨hF,h5⟩
  refine ⟨F.image (project h), (Finset.card_image_of_injOn (pentagon_quotient_inj hp cf ct co ord hn hf)).trans h5,?_⟩
  have step (s : Finset (Fin M.size)) : (s.image h).image (project h) = s.image (project h) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => ((dart_fiber ord x (h x)).2 (Or.inr (Or.inl rfl))).symm
  rw [single_pentagon_orbit hp cf ct co ord hn hf]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [step F, step (F.image h), step F]
  simp
end
private theorem image_face {F} (hf : F ∈ orbits (face M)) (hc : Commute h (face M)) :
    F.image h ∈ orbits (face M) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_image.mpr ⟨h x,Finset.mem_univ _,(orbit_image hc x).symm⟩

open Classical in
theorem invariant_card (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    (ord : h ^ 3 = 1) (hn : h ≠ 1) {F : Finset (Fin M.size)} (inv : F.image h = F) :
    F.card = (F.image (project h)).card * 3 := by
  classical
  rw [Finset.card_eq_sum_card_image (project h) F]
  apply Finset.sum_const_nat
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  have mem (u) (hu : u∈F) : h u ∈ F := inv ▸ Finset.mem_image_of_mem h hu
  have fiber : F.filter (fun z => project h z = project h x) = {x,h x,h (h x)} := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact fun H => (dart_fiber ord x z).mp H.2.symm
    · intro H
      exact ⟨by rcases H with rfl|rfl|rfl; exact hx; exact mem _ hx; exact mem _ (mem _ hx),
        ((dart_fiber ord x z).mpr H).symm⟩
  have nf (z) : h z ≠ z := fun bad => hn (dart_faithful hp cf ct bad)
  have nf2 : h (h x) ≠ x := fun bad => nf x ((congrArg h bad).symm.trans (three_apply ord x))
  rw [fiber]
  simp [(nf x).symm,(nf (h x)).symm,nf2.symm]

open Classical in
theorem quotient_face_card {F : Finset (Fin M.size)} (hp : IsPatch w M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (hn : h≠1)
    (hf : F ∈ orbits (face M)) :
    (F.image (project h)).card = if F.image h = F then F.card / 3 else F.card := by
  classical
  split_ifs with inv
  · rw [invariant_card hp cf ct ord hn inv,Nat.mul_div_cancel _ (by decide : 0<3)]
  · apply Finset.card_image_of_injOn
    have ne2 : (F.image h).image h ≠ F := by
      intro H
      exact inv ((congrArg (Finset.image h) H).symm.trans (triple_image ord F))
    have hf' := image_face hf (ct.mul_right cf)
    have hf'' := image_face hf' (ct.mul_right cf)
    intro x hx y hy eqn
    rcases (dart_fiber ord x y).1 eqn with rfl|rfl|rfl
    · rfl
    · exact False.elim (Finset.disjoint_left.mp (disjoint_orbits hf hf' (Ne.symm inv))
        hy (Finset.mem_image_of_mem h hx))
    · exact False.elim (Finset.disjoint_left.mp (disjoint_orbits hf hf'' ne2.symm)
        hy (Finset.mem_image_of_mem h (Finset.mem_image_of_mem h hx)))

private theorem pow_descend {k} {f g : Perm (Fin k)} (c : Commute f g) (i : ℕ) (x) :
    ((descend c)^i) (project g x) = project g ((f^i) x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ',pow_succ' f,Perm.mul_apply,ih]; rfl

open Classical in
theorem projected_face_cycle {F} (cf : Commute h M.flip) (ct : Commute h M.turn)
    (hf : F ∈ orbits (face M)) :
    (descend (ct.mul_right cf).symm).IsCycleOn (F.image (project h)) := by
  classical
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
  let f := face M
  let c : Commute f h := (ct.mul_right cf).symm
  have cyc := isCycleOn_orbit f x
  have lift (u) (hu : u ∈ orbit f x) : project h u ∈ (orbit f x).image (project h) :=
    Finset.mem_image_of_mem _ hu
  refine ⟨⟨?_,(descend c).injective.injOn,?_⟩, ?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact lift _ (cyc.1.mapsTo hu)
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,hv,eqn⟩ := cyc.1.surjOn hu
    exact ⟨project h v,lift _ hv,congrArg (project h) eqn⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,eqn⟩ := (cyc.2 hu hv).exists_nat_pow_eq
    exact ⟨(i:ℤ),by rw [zpow_natCast]; exact (pow_descend c i u).trans (congrArg (project h) eqn)⟩

open Classical in
/-- Interior five-cycles of the quotient come precisely from original pentagons.
A stabilized hexagon becomes a two-cycle and a nonstabilized hexagon stays a six-cycle. -/
theorem quotient_interior {F} (hp : IsPatch w M) (cf : Commute h M.flip) (ct : Commute h M.turn)
    (ord : h^3=1) (hn : h≠1) (hf : F ∈ inside M) :
    (F.image (project h)).card = 5 ↔ F.card=5 := by
  have hsize := hp.2.2.2.2.2.2.2.2.2.1 F hf
  rw [quotient_face_card hp cf ct ord hn (Finset.mem_erase.mp hf).2]
  rcases hsize with H|H
  · simp [moves_five hp cf ct ord hn H,H]
  · split_ifs <;> simp [H]
/-- For positive side length the exterior has at least nine darts. No interior
face can be its image under an orientation-preserving dart relabelling. -/
theorem preserves_outside {n} (_hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) : (outside M).image h = outside M := by
  classical
  by_contra ne
  have hf : outside M ∈ orbits (face M) := Finset.mem_image.mpr ⟨M.root,Finset.mem_univ _,rfl⟩
  have img := image_face hf (ct.mul_right cf)
  have ins : (outside M).image h ∈ inside M := Finset.mem_erase.mpr ⟨ne,img⟩
  have sizes := hp.2.2.2.2.2.2.2.2.2.1 _ ins
  rw [Finset.card_image_of_injective _ h.injective, outside_length hp] at sizes
  omega

theorem flip_not_outside (hp : IsPatch w M) {d} (hd : d ∈ outside M) : M.flip d ∉ outside M := by
  intro hflip
  have both := ((Finset.mem_filter.mp hd).2).symm.trans (Finset.mem_filter.mp hflip).2
  have returns : face M (M.flip d) = M.turn d := by simp [face,Perm.mul_apply,(hp.1 d).1]
  have inFace : (face M).SameCycle d (M.turn d) := returns ▸ both.apply_right
  have fixed := hp.2.2.2.2.2.2.2.1 d (M.turn d) inFace Perm.SameCycle.rfl.apply_right
  have trivial : orbit M.turn d = {d} := by
    ext e
    simp only [orbit,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun H => (H.eq_of_left fixed.symm).symm,fun H => H.symm.sameCycle M.turn⟩
  have deg := hp.2.2.2.2.2.2.2.2.1 d
  simp [degree,trivial] at deg

/-- A rotation of unsigned exterior edges forces the same shift on their
distinguished exterior darts: the other dart is interior. -/
theorem shift_from_edges {n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) {d e} (hd : d∈outside M)
    (he : e∈outside M) (edge : ({d,M.flip d} : Finset _).image h = {e,M.flip e}) : h d=e := by
  have mem := Finset.mem_image_of_mem h (Finset.mem_insert_self d {M.flip d})
  rw [edge] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  refine mem.resolve_right fun bad => flip_not_outside hp he ?_
  rw [←bad,←preserves_outside hn hp cf ct]
  exact Finset.mem_image_of_mem h hd

theorem rim_of_edge_shift {n t} (hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ht : t=1 ∨ t=2)
    {d} (hd : d ∈ outside M) (edge : let e := ((face M)^((2*n+1)*t)) d
       ({d,M.flip d} : Finset _).image h = {e,M.flip e}) : ∀ F ∈ pentagons M, rim M F := by
  apply rim_of_side_shift hp cf ct ht hd
  apply shift_from_edges hn hp cf ct hd _ edge
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.pow_right⟩
open Classical in
/-- The exterior quotient cycle is distinguished. For n=2 it also has five
darts and must be excluded when counting interior pentagons. -/
theorem exterior_quotient_size {n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h ^ 3=1) (ne : h≠1) :
    ((outside M).image (project h)).card=2*n+1 := by
  have eqn := invariant_card hp cf ct ord ne (preserves_outside hn hp cf ct)
  rw [outside_length hp] at eqn
  omega

theorem quotient_flip_has_no_fixed_dart (hp : IsPatch w M) (cf : Commute h M.flip)
    (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1) (q : DartOrbits h) :
    descend cf.symm q ≠ q := by
  obtain ⟨d⟩ := q
  intro H
  change project h (M.flip d) = project h d at H
  have f := (hp.1 d).1
  rcases (dart_fiber ord d (M.flip d)).1 H.symm with bad|bad|bad
  · exact (hp.1 d).2 bad
  · rw [bad,←at_comm cf,bad] at f
    exact ne (dart_faithful hp cf ct ((congrArg h f).symm.trans (three_apply ord d)))
  · rw [bad,←at_comm cf,←at_comm cf,bad,three_apply ord (h d)] at f
    exact ne (dart_faithful hp cf ct f)
end NanoconeRotation
#print axioms NanoconeRotation.every_pentagon_on_rim
#print axioms NanoconeRotation.rim_of_edge_shift
#print axioms NanoconeRotation.one_quotient_pentagon
#print axioms NanoconeRotation.quotient_face_card
#print axioms NanoconeRotation.projected_face_cycle
#print axioms NanoconeRotation.exterior_quotient_size
#print axioms NanoconeRotation.quotient_flip_has_no_fixed_dart
