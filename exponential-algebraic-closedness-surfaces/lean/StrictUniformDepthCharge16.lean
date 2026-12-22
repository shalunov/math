module
public import ECCountDepthBudget16
public import StrictUniformAmbientCharge16
public import StrictUniformPriorFactors16
@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
open Set Filter Topology Algebra Metric Matrix Real MeromorphicOn
open scoped Classical NNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Leaf16.Spread Leaf16.Spread.OldArc StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem uniform_depth_charge (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(E:Rows n k)(C:Rows b n)(D:Rows n b)(split:E*A+D*C=1)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀T,relativeEval hq sf.1.1 (noneRows n) A T=0↔F∣T)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)
    : ∃j:Fin 2,∃r>0,∀(B:DifferentialLeaf (OldRing q A))(e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A)
    (comm:∀a:OldRing q A,e (fracIn a)=a.val)(g:LaurentOver (baseRing q A) b)(p:MvPolynomial (Coord n) ℂ)
    (P:LaurentRing (T B.L) b)(N:ℕ)
    (hch:∀W:Polynomial (OldRing q A),Charged (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) W P
      (clockMap (leafChange B e (includeCoeffs q A b g))) (clockMap (leafChange B e (MvPolynomial.aeval (inverseCoordinates q A E D) p))) N),
    ∃m:PriorMark q A,∃u>0,∃d>0,∀γ ε:ℝ,0<ε→∃β:ℝ,∀ᶠY:ℝ in atTop,
      ∀t∈ball (0:ℂ) r,t≠0→‖t‖≤1→Y=‖t‖⁻¹→∀x∈ball (imagCenter v) r,
      let Q:=scale w.b (t,x);let Z:=scale w.a (t,x);let T:=2*(4*(exp (β*Z))^3)^2
      let F0:=fixedMark w A (rawSlow A L.eqn) t;let y:=graph (restored w t x)
      exp (-(γ*Z))≤‖fixedMark w A m.form t x‖→F0 x=0→physicalCut A C g y=0→‖MvPolynomial.eval (coords y) p‖≤exp (-d*Q)→
      ∃M:GraphDisc w A q t x j T F0,∃a∈Icc u (u+1),2*T*exp (-u*Q)≤ε/Q ∧
        (N:ℤ)≤∑ᶠs,divisor (fun s=>(residualPresentation A B P).atPoint C t (restored w t (M.h s))) (closedBall 0 (exp (-a*Q))) s:=by
  obtain ⟨j,mc,mn,mf,mrd,cm,cmp,rm,rmp,mnlow⟩:=actual_minor_cut hq sf st w base A ai sat kp kn lo hi L pf ker ord v vi
  obtain ⟨r,rp,ambient⟩:=uniform_ambient_charge hq sf w base v vi A C L ord
  obtain ⟨rl,rlp,fact⟩:=PriorMark.uniform_factors (q:=q) (I:=Fin 4) w _ vi ord
  let ρ:=min (r/2) (min rm rl)
  have ρp:0<ρ:=lt_min (by positivity) (lt_min rmp rlp)
  have l₀:ρ≤r/2:=min_le_left .. 
  have l₁:ρ≤rm:=(min_le_right ..).trans (min_le_left ..)
  have l₂:ρ≤rl:=(min_le_right ..).trans (min_le_right ..)
  refine ⟨j,ρ,ρp,?_⟩;intro B e comm g p P N hch
  obtain ⟨gc,gn,gf,grd,actual⟩:=source_on_graph hq sf.1.1 w A E C D split B e comm g p
  obtain ⟨cc,cn,cf,crd,c,cp,u,up,d,dp,J,D₀,charge⟩:=ambient j B P _ _ N (hch _)
  let M0:PriorMark q A:=⟨mc,mn,mf,mrd⟩
  let M1:PriorMark q A:=⟨gc,gn,gf,grd⟩
  let M2:PriorMark q A:=⟨cc,cn,cf,crd⟩
  let M3:PriorMark q A:=⟨guardPoly A L.guard,guardPoly_nonzero hq sf.1.1 A L.guard L.guard_ne,priorGuard A L.guard,fun φ x t ft=>guardPoly_read A L.guard t x φ ft⟩
  let ms:Fin 4→PriorMark q A:=![M0,M1,M2,M3]
  obtain ⟨cl,clp,factors⟩:=fact ms
  refine ⟨PriorMark.product ms,u,up,d,dp,?_⟩
  intro γ ε ep
  obtain ⟨β,βp,budget⟩:=clock_budget w.pos w.gap cp rp up J (γ+cl+2*cm) D₀ ε ep
  refine ⟨β,?_⟩
  filter_upwards [budget] with Y bgt
  intro t ht nt small yy x hx Q Z T F0 y deep slow fast excluded
  have za:Y^w.a=Z:=by simp only [yy,Z,scale,inv_pow]
  have qb:Y^w.b=Q:=by simp only [yy,Q,scale,inv_pow]
  dsimp only at bgt
  rw [za,qb] at bgt
  obtain ⟨two,kr,db,ek,erk,e2k,disc,sk,disc2,pitch⟩:=bgt
  have zp:0≤Z:=by dsimp [Z,scale];positivity
  have βm:γ+cl+2*cm≤β:=le_trans (le_max_left ..) βp.le
  have β₀:γ+cl≤β:=by linarith
  have individual(i:Fin 4):exp (-((γ+cl)*Z))≤‖fixedMark w A (ms i).form t x‖:=
    depth_lower (deep.trans (factors t (ball_subset_ball l₂ ht) nt x (ball_subset_ball l₂ hx) i))
  have gm:fixedMark w A (priorGuard A L.guard) t x≠0:=norm_pos_iff.mp ((exp_pos _).trans_le (individual 3))
  have rd:fixedMark w A gf t x≠0:=norm_pos_iff.mp ((exp_pos _).trans_le (individual 1))
  have low:=mnlow t (ball_subset_ball l₁ ht) nt small x (ball_subset_ball l₁ hx) slow gm
  have deriv:=depth_to_budget βm zp (minor_lower ((individual 0).trans low))
  have strong(i:Fin 4): (exp (β*Z))⁻¹≤‖fixedMark w A (ms i).form t x‖:=depth_to_budget β₀ zp (individual i)
  obtain ⟨M,mass⟩:=charge t (ball_subset_ball (l₀.trans (by linarith)) ht) nt small x (ball_subset_ball l₀ hx) _ two kr db ek erk e2k deriv slow (strong 3) (strong 2) disc sk disc2
  have tp:0<T:=by dsimp [T];positivity
  obtain ⟨G,H⟩:=actual t x j T tp F0 M rd
  obtain ⟨a,ha,hm⟩:=mass (G.trans fast) (H ▸ excluded)
  exact ⟨M,a,ha,pitch,hm⟩
end EAC.ResultI.Weighted15.Block16
end

