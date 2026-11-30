import PrimePolygons
open OMA.S_oeis_a358746

/-- Literal source read independently as six geometric incidence inequalities.
Here each chord is counted once, using its smaller endpoint first. -/
theorem prime_card_check {n : ℕ} (hp : n.Prime) (ho : Odd n) (hn : 3≤n) (p : ℂ)
    (outside : ∀ j<n, p≠Complex.exp (2*Real.pi*Complex.I*(j:ℂ)/(n:ℂ))) :
    let chords := {e : ℕ × ℕ | e.1<e.2 ∧ e.2<n ∧
      ‖p-(Complex.exp (2*Real.pi*Complex.I*(e.1:ℂ)/(n:ℂ))+
        Complex.exp (2*Real.pi*Complex.I*(e.2:ℂ)/(n:ℂ)))/2‖ =
        ‖Complex.exp (2*Real.pi*Complex.I*(e.1:ℂ)/(n:ℂ))-
          Complex.exp (2*Real.pi*Complex.I*(e.2:ℂ)/(n:ℂ))‖/2}
    chords.ncard≤2 := by
  intro chords
  by_contra! many
  have bound := ShannonPrimePolygon.prime_polygon n hp ho hn p outside (show 2≤chords.ncard by omega)
  change chords.ncard=2 at bound
  omega

#print axioms prime_card_check
#print axioms ShannonPrimePolygon.prime_polygon
