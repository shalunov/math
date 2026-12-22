module
public import OrdinaryUniformMass16
public import OrdinaryCoefficientNormal16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Ordinary16 Weighted15 Normal14 Density
variable {d n N:ℕ} {W:Set (Point n)} {L:Layout W d} {S:Set (Vec N)} {π:Vec N→Vec 3}
set_option maxHeartbeats 120000 in
theorem Catalogue.actual_local_mass (C:Catalogue L)(i:Occupied C.occ)(Q:WeightCone n→L[ℝ]ℝ×ℝ)
    (pr:ClosedPrime S)(dim:¬AtLeast S id 4)(B:TraceBank S π)(H:Vec N→L[ℂ]Vec n)(P:Vec N→L[ℂ]Vec 3)
    (normals:∀x:Vec N,((P x 1).im,(P x 2).im)=Q (realVector (H x)))
    (K:Set (Vec N))(kc:IsCompact K):
    ∃M:ℝ≥0∞,M≠⊤ ∧ ∀ε:ℝ,0<ε→B.graphMeasure (C.cylinderDensity i Q H P ε) K≤M:=by
  let p:=fun j:Fin 3=>Fan.linearPoly ((ContinuousLinearMap.proj (R:=ℂ) j).comp P)
  have evals (x:Vec N) (j):eval x (p j)=P x j:=Fan.linearPoly_eval ((ContinuousLinearMap.proj (R:=ℂ) j).comp P) x
  obtain ⟨R,r⟩:=kc.exists_bound_of_continuousOn P.continuous.continuousOn
  let b:ℝ:=(C.occ i.val.1 i.val.2:ℝ)*normal.upper
  have bn:0≤b:=mul_nonneg (Nat.cast_nonneg _) normal.upper_pos.le
  let J:Finset (Fin 3):={1,2}
  have card:J.card=2:=by decide
  obtain ⟨M,fin,lim⟩:=scaled_strip_mass pr dim p B K kc.isClosed.measurableSet J R (1+‖Q‖) b (by positivity)
  refine ⟨M,fin,fun ε ep=>?_⟩
  let w:=fun x:Vec N=>ENNReal.ofReal (C.coefficient i Q ε (realVector (H x)))
  have eq (g:Vec 3→Vec N):Weighted15.projected p g=P∘g:=by
    funext x j;change eval (g x) (p j)=P (g x) j;exact evals (g x) j
  have ans:=lim ε ep w (fun x _=>by
    rw [card,←ENNReal.ofReal_pow ep.le,←ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal (C.coefficient_bounds i Q ε _).2) (fun x hx bad=>by
    by_contra nz;apply bad
    have z:=C.coefficient_normal i Q ep (realVector (H x)) (fun h=>nz (by simp [w,h]))
    have dd:=normals x
    rw [←dd,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at z
    intro j _;dsimp only;rw [evals]
    have bd:‖P x j‖≤R:=(norm_le_pi_norm _ j).trans (r _ hx)
    have re:= (Complex.abs_re_le_norm (P x j)).trans bd
    have im:= (Complex.abs_im_le_norm (P x j)).trans bd
    change (P x j).re∈Icc (-R) R ∧ (P x j).im∈Icc (-(if j∈J then (1+‖Q‖)*ε else R)) (if j∈J then (1+‖Q‖)*ε else R)
    refine ⟨abs_le.mp re, abs_le.mp ?_⟩
    by_cases jh:j∈J
    · rw [if_pos jh];have ej:j=1 ∨ j=2:=by simpa only [J,Finset.mem_insert,Finset.mem_singleton] using jh
      rcases ej with rfl|rfl;exact z.1;exact z.2
    · rw [if_neg jh];exact im)
  change B.graphMeasure (fun g v=>w (g v)*detDensity (P∘g) v^2) K≤M
  simpa only [eq] using ans
end EAC.ResultI.StrictCone.Newton16
end

