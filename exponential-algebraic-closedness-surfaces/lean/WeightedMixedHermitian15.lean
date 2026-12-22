module
public import WeightedMeasureBank15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem mixed_test_conj {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n) (h:Vec n→ℂ) (hc:Continuous h) (hh:HasCompactSupport h)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ):
    conj (leviAction S π p q h (wall A ε) (wall B δ))=
      leviAction S π q p (fun y=>conj (h y)) (wall A ε) (wall B δ):=by
  rw [mixed_action S pr up π p q h hc hh A B ep dp,mixed_action S pr up π q p (fun y=>conj (h y)) (Complex.continuous_conj.comp hc) (hh.comp_left (map_zero (starRingEnd ℂ))) A B ep dp]
  simp only [map_sum,cycleCoeff_conj,map_mul,mixedWeight,map_div₀,Complex.conj_ofReal,map_ofNat]

theorem mixed_real_conj {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n) (h:Vec n→ℝ) (hc:Continuous h) (hh:HasCompactSupport h)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ):
    conj (leviAction S π p q (fun y=>(h y:ℂ)) (wall A ε) (wall B δ))=
      leviAction S π q p (fun y=>(h y:ℂ)) (wall A ε) (wall B δ):=by
  simpa only [Function.comp_def,Complex.conj_ofReal] using mixed_test_conj pr up π p q _ (Complex.continuous_ofReal.comp hc) (hh.comp_left Complex.ofReal_zero) A B ep dp
end EAC.ResultI.Weighted15.Fan
end
