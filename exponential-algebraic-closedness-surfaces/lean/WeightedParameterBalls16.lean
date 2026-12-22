module
public import WeightedFixedCollar16
public import WeightedParameterControl16
public import WeightedCoupledTail16
public import WeightedFixedSpatialCut16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
variable {n:ℕ}{V:Set (Point n)}
def extendFamily {u m n p:ℕ}(q:ℕ)(F:MvPolynomial (Vars u m n p) ℂ):MvPolynomial (Vars u m n (p+q)) ℂ:=
  rename (Sum.map id (Sum.map id (Sum.map id (Fin.castAdd q)))) F
theorem extend_family {u n p q:ℕ}(H:Rows p n)(N:Rows q n)(F:MvPolynomial (Vars u 3 n p) ℂ)(f:Vec 3→Vec n)(θ:Vec u)(t:ℂ):
    flatFamily f (Fin.append H N) (extendFamily q F) θ t=flatFamily f H F θ t:=by
  funext z;unfold flatFamily extendFamily;rw [eval_rename];congr 2
  funext j;rcases j with j|j
  · rfl
  · rcases j with j|j
    · rfl
    · rcases j with j|j
      · rfl
      · change Complex.exp (lin (Fin.append H N (Fin.castAdd q j)) _) = _
        rw [show Fin.append H N (Fin.castAdd q j)=H j from Fin.append_left ..];rfl
theorem family_pitch_balls (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))
    {u b:ℕ}(H:Rows b n)(L:ℕ)(ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L):
    ∃R ε:ℝ,0<R∧0<ε∧∀(F G:MvPolynomial (Vars u 3 n b) ℂ),
    ∀{χ:Plane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→
    ∃α β:ℝ≥0∞,α≠⊤∧β≠⊤∧∀θ:Vec u,∀{t:ℂ},t≠0→‖t‖≤1→‖t‖≤R→∀{S:Set Plane},
    let f:=flatFamily (jointPhysical w) H F θ t;let g:=flatFamily (jointPhysical w) H G θ t
    ∀(B:PatchBank f S),(∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)→
    (∀x∈S,AnalyticAt ℂ g x)→∀y∈closedBall (planeCenter v) (4*R),∀s:ℝ,0≤s→s≤R→s≤ε*‖t‖^L→
    B.area (closedBall y s)≤α*(ENNReal.ofReal s)^2 ∧B.darg χ g (closedBall y s)≤β*ENNReal.ofReal s:=by
  obtain ⟨O,oh,_,core⟩:=family_physical_measures w v inside code
  obtain ⟨ε,ep,U,uh,_,run⟩:=core (u:=u) H L ord
  obtain ⟨R,rp,fit⟩:=static_collar v oh uh
  refine ⟨R,ε,rp,ep,?_⟩;intro F G χ sc hc
  obtain ⟨a,b,an,bn,measure⟩:=run F G
  obtain ⟨φ,sm,eq,k,kp,bound⟩:=fixed_test sc hc
  refine ⟨a,b*ENNReal.ofReal k,an,by finiteness,?_⟩
  intro θ t tn ts tr S f g B coord ag y ym s sp sr small
  have fit'(x)(xm:x∈closedBall y s):=fit tr x (show x∈closedBall (planeCenter v) (9*R) by
    have eq:dist y (planeCenter v)≤4*R:=ym;have eq':dist x y≤s:=xm
    rw [mem_closedBall];linarith [dist_triangle x y (planeCenter v)])
  have raw:=measure θ tn ts (pairVec y) (fit' y (mem_closedBall_self sp)).2 B coord isClosed_closedBall.measurableSet
    (fun x h=>ag x h.1) (fun x h=>⟨(fit' x h.2).1,(fit' x h.2).2,(pairVec_dist ..).trans ((show dist x y≤s from h.2).trans small)⟩)
    y s sp inter_subset_right
  exact ⟨raw.1,(eq t ▸ raw.2 φ sm k kp (fun x _=>bound _))⟩
end EAC.ResultI.Weighted15.Divisor16
end
