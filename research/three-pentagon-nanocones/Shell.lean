import EarCounts
import ShortChord
open OMA.S_oeis_a197988 NanoconePlanarCut NanoconeChordCycle NanoconeRimChords NanoconeCurvature NanoconeRotation Equiv
namespace NanoconeShell

/-- A short chord would bound a set of faces with at most one pentagon,
while the curvature congruence demands at least two. -/
theorem no_chord_of_counts {M : MapData} {n} (hn : 0<n) (hp : IsPatch (boundary n) M)
    {h : Perm (Fin M.size)} (cf : Commute h M.flip) (ct : Commute h M.turn) (ord : h^3=1) (ne : h≠1)
    (bounds : ∀ a∈outside M, ∀ k : ℕ, 0<k → k<2*n+1 → degree M a=3 → degree M ((face M^k) a)=3 →
      let A := ((Finset.Ioo 0 k).filter (fun i=>degree M ((face M^i) a)=2)).card
      let B := ((Finset.Ioo 0 k).filter (fun i=>degree M ((face M^i) a)=3)).card
      B≤A ∧ A≤B+2) (x) : ¬chord M x := by
  intro ch
  obtain ⟨a,ha,k,lo,hi,da,db,rad⟩ := NanoconeShortChord.short hn hp cf ct ord ne ch
  have kl : k<(outside M).card := by rw [outside_length hp];omega
  obtain ⟨f,ext,rim,cut⟩ := NanoconeEar.colors hp ha lo kl rad
  have ⟨one,two⟩ := NanoconeEar.level_counts hp ha lo kl db rad f ext rim cut
  have pos := bounds a ha k lo hi da db
  have high := two_pentagons (NanoconeEar.selected_inside f ha ext) hp
  have low := NanoconeEar.pentagon_bound hn hp cf ct ord ne ha hi.le f ext rim
  change pent (NanoconeEar.selected f)≤1 at low
  exact (by omega : ¬ 2≤pent (NanoconeEar.selected f)) (high (by rw [one,two];dsimp at pos;omega) (by rw [one,two];dsimp at pos;omega))
end NanoconeShell
#print axioms NanoconeShell.no_chord_of_counts
