import OMAStatements.S_oeis_a269777

namespace HardinFive
open OMA.S_oeis_a269777
local instance {n} (w : Word n) : Decidable (Valid w) := by unfold Valid; infer_instance

private theorem succNe {n : ℕ} (hn : 0<n) (x : Letter n) : x+1 ≠ x := by
  intro h
  have hzero : (1 : Letter n) = 0 := add_left_cancel (show x+1=x+0 by simpa using h)
  have hval := congrArg Fin.val hzero
  simp [Nat.mod_eq_of_lt (by omega : 1<n+1)] at hval

private def shapeL {n : ℕ} (p : Letter n × Letter n) : Word n :=
  (p.1,p.1,p.1+1,p.1+1,p.2)
private def shapeR {n : ℕ} (p : Letter n × Letter n) : Word n :=
  (p.2,p.1,p.1,p.1+1,p.1+1)
private def shapeM {n : ℕ} (p : Letter n × Letter n) : Word n :=
  (p.1,p.1,p.2,p.1+1,p.1+1)
private def midArgs (n : ℕ) : Finset (Letter n × Letter n) :=
  Finset.univ.filter fun p => p.2 ≠ p.1 ∧ p.2 ≠ p.1+1

private theorem badShape {n : ℕ} (hn : 0<n) (w : Word n) :
    ¬Valid w ↔ (∃ p, shapeL p = w) ∨ (∃ p, shapeR p = w) ∨
      ∃ p ∈ midArgs n, shapeM p = w := by
  obtain ⟨a,b,c,d,e⟩ := w
  have h : ∀ x : Letter n, x+1 ≠ x := succNe hn
  have h' : ∀ x : Letter n, x ≠ x+1 := fun x => (h x).symm
  simp only [shapeL, shapeR, shapeM, midArgs, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq, exists_and_left, exists_eq_left, Valid, repeated]
  split_ifs <;> simp_all [List.isChain_cons_cons] <;> grind

private theorem badCard (n : ℕ) (hn : 0<n) :
    (Finset.univ.filter fun w : Word n => ¬Valid w).card = 2*(n+1)^2 + (n+1)*(n-1) := by
  classical
  let L := (Finset.univ : Finset (Letter n × Letter n)).image shapeL
  let R := (Finset.univ : Finset (Letter n × Letter n)).image shapeR
  let M := (midArgs n).image shapeM
  have heq : (Finset.univ.filter fun w : Word n => ¬Valid w) = (L ∪ R) ∪ M := by
    ext w
    simp only [L, R, M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, badShape hn, or_assoc]
  have hl : Function.Injective (@shapeL n) := by rintro ⟨x,y⟩ ⟨z,t⟩ h; simpa [shapeL] using h
  have hr : Function.Injective (@shapeR n) := by rintro ⟨x,y⟩ ⟨z,t⟩ h; simp [shapeR] at h; grind
  have hm : Function.Injective (@shapeM n) := by rintro ⟨x,y⟩ ⟨z,t⟩ h; simp [shapeM] at h; grind
  have hne : ∀ x : Letter n, x+1 ≠ x := succNe hn
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]; simp [L, R, shapeL, shapeR, Prod.forall]; grind
  have hdisM : Disjoint (L ∪ R) M := by
    rw [Finset.disjoint_left]; simp [L, R, M, shapeL, shapeR, shapeM, midArgs, Prod.forall]; grind
  have hcount : (midArgs n).card = (n+1)*(n-1) := by
    let t : Finset (Letter n × Letter n) := (Finset.univ : Finset (Letter n)).biUnion
      (fun x => (({x, x+1} : Finset (Letter n))ᶜ).image fun y => (x,y))
    have ht : midArgs n = t := by
      ext ⟨x,y⟩
      simp [midArgs, t]
    rw [ht, Finset.card_biUnion]
    · have hcard (x : Letter n) : ((({x, x+1} : Finset (Letter n))ᶜ).image fun y => (x,y)).card = n-1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Finset.card_compl,
          Finset.card_pair (hne x).symm, Fintype.card_fin]
        omega
      simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    · intro i _ j _ hij
      simp [Function.onFun, Finset.disjoint_left]
      grind
  rw [heq, Finset.card_union_of_disjoint hdisM, Finset.card_union_of_disjoint hdis]
  simp only [L,R,M, Finset.card_image_of_injective _ hl, Finset.card_image_of_injective _ hr,
    Finset.card_image_of_injective _ hm, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcount]
  ring

private def P (x : ℤ) : ℤ := x^5 + 5*x^4 + 10*x^3 + 7*x^2+x

private theorem closedForm (n : ℕ) (hn : 0 < n) : (a n : ℤ) = P n := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Word n))) Valid
  rw [badCard n hn, Finset.card_univ] at h
  have hc : (Finset.univ.filter (fun w : Word n => Valid w)).card = a n := by
    simp [a, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc] at h
  simp only [Word, Fintype.card_prod, Fintype.card_fin] at h
  have hi := congrArg (fun k : ℕ => (k : ℤ)) h
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hi
  unfold P
  linarith only [hi]

private theorem coeffNat (n : ℕ) : c (n : ℤ) = P n := by
  by_cases hn : n=0
  · subst n; norm_num [c,P]
  · have hp : 0 < (n : ℤ) := by omega
    simpa [c, show 0<n by omega] using closedForm n (by omega)

private theorem convLarge (j : ℤ) (hj : 6 ≤ j) : conv j = 0 := by
  have h (k : ℤ) (hk : 0 ≤ k) : c k = P k := by simpa [Int.toNat_of_nonneg hk] using coeffNat k.toNat
  unfold conv
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega),
    h _ (by omega), h _ (by omega), h _ (by omega)]
  unfold P
  ring

end HardinFive

open OMA.S_oeis_a269777 HardinFive

theorem OMA.solution : type_of% @OMA.S_oeis_a269777.main := by
  constructor
  · intro j
    by_cases hj : j < 6
    · interval_cases j <;> norm_num [conv,c,closedForm,P]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤j)
      rw [convLarge _ (by omega)]
      rw [Nat.add_comm 6 k]
      rfl
  · intro n hn
    have hh (j : ℕ) (hj : 0 < j) : (a j : ℤ) = P j := closedForm j hj
    rw [hh _ (by omega), hh _ (by omega), hh _ (by omega), hh _ (by omega),
      hh _ (by omega), hh _ (by omega), hh _ (by omega)]
    push_cast [Nat.cast_sub (by omega : 1≤n), Nat.cast_sub (by omega : 2≤n),
      Nat.cast_sub (by omega : 3≤n), Nat.cast_sub (by omega : 4≤n),
      Nat.cast_sub (by omega : 5≤n), Nat.cast_sub (by omega : 6≤n)]
    unfold P
    ring

