module
public import StrictPhysicalEquation15
public import WeightedLeafAx16
@[expose] public section
noncomputable section
open Set Algebra Filter Topology Polynomial
namespace EAC.ResultI.Weighted15.Leaf16
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows
variable {n:ℕ} {V:Set (Point n)}
set_option maxHeartbeats 400000
theorem chart_polys_realized (w:WeightedContact V) (b:Fin 2→ℝ)
    (inside:imagCenter b∈w.O)(pr:ClosedPrime (addClosure V))(base:w.onBase):
    ∀ᶠ z in 𝓝 (center b), z 0≠0 → ∃τ:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]ℂ,
        (fun j=>τ (paramPoly w (addClosure V) j))=z:=by
  let S:=addClosure V
  filter_upwards [joint_complex_onBase pr w base b inside,joint_parameters w b inside] with z act inv nt
  let τ:Polynomial (CoordRing S)→ₐ[ℂ]ℂ:=pointTime S _ (act nt) (z 0)
  have c(j:Fin n):τ (chartPoly w (addClosure V) j)=w.s (unpack z) j:=seen_chart w S (z 0) nt _ (act nt) j
  refine ⟨τ,?_⟩
  funext j
  cases j using Fin.cases with
  | zero=>exact pointTime_X S _ (act nt) _
  | succ l=>simp only [paramPoly,Fin.cons_succ,map_sum,map_mul,AlgHom.commutes,c];exact inv l

theorem free_of_places {A:Type} [CommRing A] [Algebra ℂ A] (q:Fin 3→A) (x:Vec 3)
    (places:∀ᶠ z in 𝓝 x,z 0≠0→∃τ:A→ₐ[ℂ]ℂ,(fun j=>τ (q j))=z):
    AlgebraicIndependent ℂ q:=by
  apply algebraicIndependent_iff.mpr
  intro P vanish
  apply constant_germ (x:=x)
  apply remove_head_zero (d:=2) (f:=fun z=>MvPolynomial.eval z P) (polynomial_analytic P x)
  filter_upwards [places] with z az nz
  obtain ⟨τ,hτ⟩:=az nz
  have zero:=congrArg τ vanish
  rw [MvPolynomial.comp_aeval_apply,hτ,MvPolynomial.aeval_eq_eval,map_zero] at zero
  exact zero
/-- Independence comes from a genuine family of places on a complex open. -/
theorem physical_parameters_free (sf:Surface V)(w:WeightedContact V)(base:w.onBase):
    AlgebraicIndependent ℂ (paramPoly w (addClosure V)):=by
  obtain ⟨b,ob⟩:=w.realInput
  exact free_of_places _ (center b) (chart_polys_realized w b (w.inside b ob) (Pivot15.additive_prime sf.1.2.1) base)
end EAC.ResultI.Weighted15.Leaf16
end
