import Ancestor
open OMA.S_oeis_a339932
example (k : ℕ) : ∃ t, 1 ≤ t ∧ t ≤ 6+k*(5+k^2) ∧ a t = k+1 := Cestnik.first_higher k
example (n D : ℕ) (hn : 0<n) (h : ∀ t, 2≤t → t≤n → a t ≤ a (t-1)+D) :
    (a n - D)^3 ≤ 3*n := Cestnik.upper_cube n D hn h
example (n D : ℕ) (hn : 0<n) (h : ∀ t, 2≤t → t≤n → a (t-1) ≤ a t+D) :
    3*n ≤ (a n+D+3)^3 := Cestnik.lower_cube n D hn h
#print axioms Cestnik.recurrence
#print axioms Cestnik.first_higher
#print axioms Cestnik.upper_cube
#print axioms Cestnik.lower_cube
