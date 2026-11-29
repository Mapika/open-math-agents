import SphinxContraction

namespace KnechtSphinx
open OMA.S_oeis_a366704

theorem source_recurrence (n : ℕ) (hn : 20 ≤ n) :
    ∀ k : ℕ, ∑ i : Fin 17, coeff i * (a (n+3*(k+i.val)) : ℤ) = 0 := by
  obtain ⟨d, e, eq⟩ := KnechtGeometry.geometry
  have h := long_products (fun t => ((e t).multiplicity : ℤ))
    (fun t k => walk ((n-14)+3*k) (e t).left₁ (e t).right₁)
    (fun t k => walk ((n-14)+3*k) (e t).left₂ (e t).right₂)
    (fun t k => walk ((n-14)+3*k) (e t).left₃ (e t).right₃)
    (fun t => walk_short _ _ _ (by omega))
    (fun t => walk_short _ _ _ (by omega))
    (fun t => walk_short _ _ _ (by omega))
  change Long (fun j => (a (n+3*j):ℤ))
  convert h using 1
  funext j
  rw [eq _ (by omega)]
  rw [show n+3*j-14 = n-14+3*j by omega]
  simp only [value, physical_agrees]

end KnechtSphinx
