import TipIso
open OMA.S_oeis_a197988 Equiv
namespace SideOneAudit
theorem witness : IsPatch [2,2,3,2,2,3,2,2,3] NanoconeTip.model := NanoconeTip.valid
theorem oriented {M : MapData} (h : IsPatch [2,2,3,2,2,3,2,2,3] M) :
    ∃ e : Fin 24 ≃ Fin M.size,
      (∀ d, e (NanoconeTip.model.flip d) = M.flip (e d)) ∧
      (∀ d, e (NanoconeTip.model.turn d) = M.turn (e d)) ∧
      (M.turn * M.flip).SameCycle (e 0) M.root := NanoconeTipIso.positive_model h
theorem count : Nat.card (Quot (fun P Q : {M : MapData // IsPatch [2,2,3,2,2,3,2,2,3] M}
    => Isomorphic P.val Q.val)) = 1 := NanoconeTipIso.first
theorem original_coefficient : PowerSeries.coeff 1 OMA.S_oeis_a197988.series = (1 : ℚ) :=
  NanoconeTipIso.coefficient
end SideOneAudit
#print axioms SideOneAudit.oriented
#print axioms SideOneAudit.count
#print axioms SideOneAudit.original_coefficient
