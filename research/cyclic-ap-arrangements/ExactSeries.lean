import ExactValues
namespace BarkerExact
open OMA.S_oeis_a334625 PowerSeries

private def blocks : PowerSeries ℤ := PowerSeries.mk fun n => ((n/6 : ℕ) : ℤ)+1
private theorem inv : blocks * ((1-X)*(1-X^6)) = 1 := by
  let ones : PowerSeries ℤ := PowerSeries.mk fun _ => 1
  have h6 : blocks * (1-X^6) = ones := by
    ext n
    simp only [mul_sub,mul_one,map_sub,coeff_mul_X_pow',blocks,ones,coeff_mk]
    split_ifs <;> omega
  have h1 : ones * (1-X) = 1 := by
    ext n
    rw [mul_sub,mul_one,map_sub,←pow_one (X : PowerSeries ℤ),coeff_mul_X_pow']
    simp only [ones,coeff_mk,coeff_one]
    split_ifs <;> omega
  rw [mul_comm (1-X),←mul_assoc,h6,h1]

theorem generating_function (ex : Exclusions) :
    PowerSeries.mk (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) *
        ((1-X)^2*(1+X)*(1-X+X^2)*(1+X+X^2)) =
      3*X^3*(1+X^6+X^10-X^12)+3*X^240*(1-X) := by
  let P := PowerSeries.mk (fun n => if n<3 then (0:ℤ) else (a n:ℤ))
  let B := blocks
  let Q := B*X^3+B*X^9+B*X^13-B*X^15+B*X^240-B*X^241
  have coeff_eq : P=Q+Q+Q := by
    ext n
    simp only [P,Q,B,blocks,map_add,map_sub,coeff_mul_X_pow',coeff_mk,exact_of_exclusions ex,answer]
    split_ifs <;> omega
  change P*_ = _
  rw [coeff_eq]
  calc
    _ = (3*X^3*(1+X^6+X^10-X^12)+3*X^240*(1-X)) *
          (B*((1-X)*(1-X^6))) := by dsimp [Q]; ring
    _ = _ := by rw [show B*((1-X)*(1-X^6))=1 from inv, mul_one]
end BarkerExact
