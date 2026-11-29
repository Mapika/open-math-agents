import Shell
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords Equiv
namespace NanoconeShell

theorem classification_of_chord_free {M n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    {h : Perm (Fin M.size)} (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1)
    (noChord : ∀ x, ¬chord M x) :
    (rimFaces M).card=3*n ∧ ((rimFaces M).filter (fun F=>F.card=5)).card=3 ∧
    ((rimFaces M).filter (fun F=>F.card=6)).card=3*n-3 ∧
    ∀ F∈rimFaces M, ∃! d, starts M F d := by
  classical
  have count := first_shell hn hp (fun d _ => noChord (M.turn d))
  have pit : (rimFaces M).filter (fun F=>F.card=5) = pentagons M := by
    ext F
    constructor
    · intro s
      obtain ⟨s,five⟩ := Finset.mem_filter.mp s
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp s).1,five⟩
    · intro p
      have rin := every_pentagon_on_rim hp cf ct (preserves_outside hn hp cf ct) ord ne F p
      obtain ⟨s,five⟩ := Finset.mem_filter.mp p
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s,rin⟩,five⟩
  have P : (pentagons M).card=3 := hp.2.2.2.2.2.2.2.2.2.2.1
  have hex : (rimFaces M).filter (fun F=>F.card=6) = (rimFaces M).filter (fun F=>F.card≠5) := by
    apply Finset.filter_congr;intro F hF
    have t := hp.2.2.2.2.2.2.2.2.2.1 F (Finset.mem_filter.mp hF).1
    omega
  have H := Finset.card_filter_add_card_filter_not (s:=rimFaces M) (fun F=>F.card=5)
  rw [pit,P,←hex,count] at H
  refine ⟨count,pit ▸ P,by omega,fun F hF => ?_⟩
  obtain ⟨inside,rim⟩ := Finset.mem_filter.mp hF
  obtain ⟨d,s⟩ := rim_face_has_start hn hp inside rim
  refine ⟨d,s,fun e t => ?_⟩
  by_contra bad
  exact noChord (M.turn e) ((repeated_forces_chord hp inside t s bad).2.1)
end NanoconeShell
#print axioms NanoconeShell.classification_of_chord_free
