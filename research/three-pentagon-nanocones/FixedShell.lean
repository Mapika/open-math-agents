import Ring
import ShortArc
/-! The geometric first shell of a rotation-fixed canonical A197988 patch. -/
namespace NanoconeFixedShell
open OMA.S_oeis_a197988 NanoconeRotation NanoconeRimStarts NanoconeRimChords Equiv

theorem no_chord {M : MapData} {n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    {h : Perm (Fin M.size)} (cf : Commute h M.flip) (ct : Commute h M.turn)
    (ord : h^3=1) (ne : h≠1) (x) : ¬chord M x := by
  apply NanoconeShell.no_chord_of_counts hn hp cf ct ord ne _ x
  intro a ha k hk short first last
  obtain ⟨lo,hi⟩ := NanoconeShortArc.short_arc hn hp ha hk short first last
  exact ⟨by omega,hi⟩

/-- Every actual fixed mark of a third-turn permutation has a chord-free
representative with exactly 3n first-shell faces. The three pentagons and
all 3n−3 hexagons each have a unique physical cubic start. -/
theorem marked {n} (hn : 0<n) {g : Perm (Fin 3)} (rot : g*g≠1)
    (v : ConeCount.Symmetric.fixed n g) :
    let M := v.1.out.val
    (∀ x, ¬chord M x) ∧ (rimFaces M).card=3*n ∧
    ((rimFaces M).filter (fun F=>F.card=5)).card=3 ∧
    ((rimFaces M).filter (fun F=>F.card=6)).card=3*n-3 ∧
    ∀ F∈rimFaces M, ∃! d, starts M F d := by
  obtain ⟨h,cf,ct,ord,ne⟩ := NanoconeMarkedRotation.fixed_class_lift hn rot v
  have free := no_chord hn v.1.out.property cf ct ord ne
  exact ⟨free,NanoconeShell.classification_of_chord_free hn v.1.out.property cf ct ord ne free⟩
end NanoconeFixedShell
#print axioms NanoconeFixedShell.no_chord
#print axioms NanoconeFixedShell.marked
