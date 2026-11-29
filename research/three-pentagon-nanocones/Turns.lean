import Histogram
/-! The interior spoke turns and the exact reversal through a zero-length sector. -/
namespace NanoconeSectors
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords NanoconeInnerShell Equiv
open private one_break from ShortArc
variable {M : MapData} {n : ℕ}
theorem cubic_inside (hp:IsPatch (boundary n) M) {x} (off:¬outerVertex M x) : degree M x=3 := by
  rcases hp.2.2.2.2.2.2.2.2.1 x with h|⟨_,b,hb,s⟩
  · exact h
  · exact (off ⟨b,hb,s.symm⟩).elim

def entry (M : MapData) (d : Fin M.size) := face M (M.turn d)
def spokeEnd (M : MapData) (d : Fin M.size) := M.flip (M.turn d)

theorem entry_eq (M : MapData) (d) : entry M d=M.turn (spokeEnd M d) := rfl

theorem long_not_next (hn:2≤n) (hp:IsPatch (boundary n) M) {d} (hd:d∈cubic M)
    (gap : degree M ((face M^2) d)=2) :
    degree M ((face M^5) d)=3 := by
  let f:=face M
  have oh : d∈outside M := (Finset.mem_filter.mp hd).1
  have out (i : ℕ) : (f^i) d∈outside M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp oh).2.pow_right⟩
  obtain ⟨k,kg,s,between⟩ := next_cubic (by omega) hp hd
  have h3 : degree M ((f^3) d)=3 := by rcases kg with rfl|rfl <;> omega
  have h1 := next_is_two hp oh (Finset.mem_filter.mp hd).2
  let a:=f d
  have ao : a∈outside M := by simpa [a] using out 1
  have h4 : degree M ((f^4) d)=2 := by
    rw [pow_succ' f 3,Perm.mul_apply];exact next_is_two hp (out 3) h3
  rcases hp.2.2.2.2.2.2.2.2.1 ((f^5) d) with h|⟨h,_⟩
  · exact h
  · exfalso
    have B:=one_break (k:=4) (by omega) hp ao (by omega)
    have forward (i:ℕ) : (f^i) a=(f^(i+1)) d := by rw [pow_succ,Perm.mul_apply]
    have bad : (0:ℕ)=3 := B (x:=0) (y:=3) (by
      change 0<4 ∧ degree M ((f^0) a)=2 ∧ degree M ((f^1) a)=2
      rw [forward,forward];exact ⟨by decide,h1,gap⟩) (by
      change 3<4 ∧ degree M ((f^3) a)=2 ∧ degree M ((f^4) a)=2
      rw [forward,forward];exact ⟨by decide,h4,h⟩)
    omega

/-- The last edge before a spoke turns by the inverse physical vertex rotation
to the next sector entry. One intervening empty sector reverses that last edge. -/
theorem turns (hp : IsPatch (boundary n) M) {d e t : Fin M.size}
    (last : face M t=spokeEnd M d) (off : ¬outerVertex M (spokeEnd M d)) :
    entry M d=M.turn.symm (M.flip t) ∧
    (entry M d=spokeEnd M e → entry M e=M.flip t) := by
  have mid : M.turn (M.flip t)=spokeEnd M d := last
  have dg:=cubic_inside hp off
  have h3: M.turn (M.turn (M.turn (spokeEnd M d)))=spokeEnd M d := by
    have h:=(NanoconeEar.cyclic M.turn _).pow_card_apply (own _ (spokeEnd M d))
    change (M.turn^degree M (spokeEnd M d)) _=_ at h
    rw [dg] at h;exact h
  have E : M.turn (M.turn (spokeEnd M d))=M.flip t :=
    M.turn.injective (h3.trans mid.symm)
  constructor
  · apply M.turn.injective;rw [M.turn.apply_symm_apply,entry_eq,E]
  · intro empty;rw [entry_eq M e,←empty,entry_eq,E]

end NanoconeSectors
#print axioms NanoconeSectors.long_not_next
#print axioms NanoconeSectors.turns
