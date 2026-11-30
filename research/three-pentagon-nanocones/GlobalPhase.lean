import LatticeBoundary
import RimEdges
namespace NanoconeFlow
open OMA.S_oeis_a197988 NanoconeRotation NanoconePlanarCut NanoconeRimPhases NanoconeRimOffsets NanoconeRimEdges NanoconeRimStarts Equiv Finset
open private orbit_image from Rotation
open private word_at from RimEdges
open private same_good from RimOffsets

/-- Shifting any exterior dart forward one side preserves its order-three orbit,
including when the chosen automorphism moves by two sides. -/
private theorem same_side {n M h} (hn:0<n) (hp:IsPatch (boundary n) M)
    (cf:Commute h M.flip) (ct:Commute h M.turn) (ord:h^3=1) (ne:h≠1)
    {a:Fin M.size} (ha:a∈outside M) (j u:ℕ) :
    project h ((face M^(j*(2*n+1)+u)) a)=project h ((face M^u) a) := by
  let f:=face M
  let L:=2*n+1
  obtain ⟨t,ht,shift⟩:=shift_on_entire_rim hn hp cf ct ord ne
  have out (k:ℕ):(f^k) a∈outside M := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.pow_right⟩
  have per: (f^(3*L)) a=a :=by
    rw [←show (outside M).card=3*L from outside_length hp]
    exact (NanoconeEar.cyclic f M.root).pow_card_apply ha
  have each (k:ℕ): project h ((f^(L+k)) a)=project h ((f^k) a) := by
    rcases ht with rfl|rfl
    · apply Eq.symm
      apply (dart_fiber ord _ _).2
      right;left
      rw [shift _ (out k),Nat.mul_one]
      rw [pow_add,Perm.mul_apply]
    · apply (dart_fiber ord _ _).2
      right;left
      rw [shift _ (out (L+k))]
      change (f^k) a=(f^(L*2)) ((f^(L+k)) a)
      rw [←Perm.mul_apply,←pow_add,show L*2+(L+k)=k+(3*L) by omega,pow_add,Perm.mul_apply,per]
  change project h ((f^(j*L+u)) a)=project h ((f^u) a)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show (j+1)*L+u=L+(j*L+u) by rw [Nat.add_mul];omega]
    exact (each _).trans ih

/-- All three exterior copies of the calibrated template have the same
pentagon position; the equivalences also apply after arbitrarily many laps. -/
theorem global_phase {g:Perm (Fin 3)} {n} (hn:0<n) (rot:g*g≠1)
    (v:ConeCount.Symmetric.fixed n g) {a} (ha:a∈outside v.1.out.val) (fwd:Bool)
    (word:boundaryWord v.1.out.val a=if fwd then boundary n else (boundary n).reverse) :
    let M:=v.1.out.val
    ∃ r:Fin n,∀ j (u:Fin (2*n+1)),
      let d:=(face M^(j*(2*n+1)+u.val)) a
      (degree M d=3 ↔ ∃ q:Fin n, u=phaseIndex fwd q) ∧
      (good M d ↔ u=phaseIndex fwd r) := by
  classical
  let M:=v.1.out.val
  obtain ⟨h,cf,ct,ord,ne⟩:=NanoconeMarkedRotation.fixed_class_lift hn rot v
  have hp:=v.1.out.property
  have co:=preserves_outside hn hp cf ct
  obtain ⟨r,gr,ur⟩:=unique_offset hn hp cf ct ord ne ha fwd word
  refine ⟨r,fun j u=>?_⟩
  let d:=(face M^(j*(2*n+1)+u.val)) a
  let e:=(face M^u.val) a
  have eqn:project h d=project h e:=same_side hn hp cf ct ord ne ha _ _
  have dh (x) : degree M (h x)=degree M x :=by
    have g : (orbit M.turn x).image h=orbit M.turn (h x):=orbit_image ct x
    exact (congrArg Finset.card g).symm.trans (card_image_of_injective _ h.injective)
  have deg:degree M d=degree M e :=by
    rcases (dart_fiber ord _ _).1 eqn with hi|hi|hi <;> rw [hi] <;> simp [dh]
  have eu:degree M e=3 ↔ ∃ q:Fin n,u=phaseIndex fwd q :=by
    rw [show degree M e=3 ↔ _ from word_at hp hn fwd word u (by omega)]
    rw [if_pos u.isLt]
    constructor
    · rintro ⟨q,hq,eqn⟩;exact ⟨⟨q,hq⟩,Fin.ext eqn⟩
    · rintro ⟨q,rfl⟩;exact ⟨q,q.isLt,rfl⟩
  refine ⟨deg ▸ eu,?_⟩
  change good M d ↔ u=phaseIndex fwd r
  constructor
  · intro gd
    have ge:=same_good cf ct co ord gd eqn
    obtain ⟨F,hF,st⟩:=ge
    obtain ⟨q,eq⟩:=eu.mp st.2.1
    subst u
    have rq:=ur q ⟨F,hF,st⟩
    exact congrArg (phaseIndex fwd) rq
  · rintro rfl
    exact same_good cf ct co ord gr eqn.symm

end NanoconeFlow
#print axioms NanoconeFlow.global_phase
