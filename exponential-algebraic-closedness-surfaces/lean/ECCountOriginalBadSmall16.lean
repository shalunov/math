module
public import ECCountSparseAbsorption16
public import ECCountSourceCharge16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1550000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def firstControl (w:WeightedContact V)(A:Rows k n)(f:ℂ→Vec 2→ℂ)(v:Fin 2→ℝ)(s:ℝ):Prop:=
  let U:=ball (planeCenter v) (5*(3*s));let W:=closedBall (planeCenter v) (4*(3*s))
  ∃bank:∀Y:ℝ,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U),
    (∀Y i,∀x∈(bank Y).P i,∃j:Bool,((bank Y).C i).τ=coordL j) ∧
    (∃β:ℝ,0≤β∧∀ᶠY:ℝ in atTop,(bank Y).area W≤ENNReal.ofReal (β*Y^w.a)) ∧
    ∀m:Presentation n k,properDepth (q:=q) A m→depthNoncapture w A m U W bank
def exclusionSmall (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)
    (F:LaurentOver (baseRing q (noneRows n)) k)(G:LaurentOver (baseRing q A) b)(s:ℝ)(p:MvPolynomial (Coord n) ℂ):Prop:=
  ∀ε:ℝ,0<ε→∃m₀:PriorMark q A,∃δ:ℝ,0<δ ∧∀γ:ℝ,∀ᶠY:ℝ in atTop,
    let t:=chartClock Y
    fullRegionMass (printedPlane w (noneRows n) A F t) (printedPlane w A C G t)
      (badSet w A C F G p m₀ (imagCenter v) s γ δ t)≤ENNReal.ofReal (ε*(Y^w.a*Y^w.b))
theorem original_exclusion_small (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(E:Rows n k)(e:Fin b↪Fin n)(D:Rows n b)(wt:∀i,scaleWeights w (e i)=w.b)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    let C:=selectRows e*w.U
    E*A+D*C=1→Indep (Fin.append A C)→
    ∀{G:LaurentRing (slowField q A) b}(M:PhysicalGenerator hq sf.1.1 A C G), Prime G→
    (∀T,relativeEval hq sf.1.1 A C T=0↔G∣T)→∃r:ℝ,0<r∧∀s:ℝ,0<s→s≤r→
    firstControl (q:=q) w A (fixedMark w A (rawSlow A L.eqn)) v s→
    ∀p:MvPolynomial (Coord n) ℂ,(∃z∈V,MvPolynomial.eval (coords z) p≠0)→exclusionSmall w v A C L.eqn M.eqn s p:=by
  intro C split ab G M pg kg
  obtain ⟨r,rp,price⟩:=original_residual_region hq sf st w wb v vi A e wt ai sat kp kn lo hi L pf ker ord code
  obtain ⟨u,up,cap,bad⟩:=adjustable_bad_mass_at_code hq sf st w wb v vi code A E C D split ai sat kp kn lo hi L pf ker ord M.eqn
  refine ⟨min r u,lt_min rp up,?_⟩;intro s sp sm old
  obtain ⟨bank,coord,total,small⟩:=old
  obtain ⟨h,hp,read⟩:=price s sp (sm.trans (min_le_left ..)) bank coord total
  obtain ⟨B,_,jets,charge⟩:=common_jet_charge_leaf hq sf st A ai sat kp kn lo hi (Fin.append A C) ab
    (fun j=>Fin.append_left A C j) (J:=Empty) (fun j=>j.elim) (fun j=>j.elim)

  have zz:(fun j:Fin b=>rowSlot q A (Fin.append A C (Fin.natAdd k j)))=(fun j=>rowSlot q A (C j)):=by
    funext j;exact congrArg (rowSlot q A) (Fin.append_right A C j)
  intro p live ε ep
  obtain ⟨φ,comm,irr,nd⟩:=genuine_clock_pair hq sf.1.1 A E C D split M pg kg p live B
  obtain ⟨c,d₀,charged⟩:=charge _ _ irr nd
  obtain ⟨d,grade,absorb⟩:=escape_degree hp ep c cap d₀
  obtain ⟨N,np,P,pn,width,ch⟩:=charged d grade
  have ps:P.coeff.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (fun eq=>pn (AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp eq)))
  let Z:=residualPresentation A B P
  obtain ⟨m,pr,limit⟩:=read B (fun P pn W=>zz ▸ jets P pn W) P Z ps
  obtain ⟨η,ep',numeric⟩:=absorb N np
  have pay:=limit (small m pr) (fun i hi=>(width i hi).2) η ep'
  obtain ⟨m₀,δ,δp,acc⟩:=bad s sp (sm.trans (min_le_right ..)) B φ comm p P N (fun W=>zz ▸ ch W)
  refine ⟨m₀,δ,δp,?_⟩;intro γ
  filter_upwards [pay,chartClock_tendsto.eventually (acc γ),eventually_gt_atTop (0:ℝ)] with Y hit estimate yp
  dsimp only at estimate ⊢
  apply absorb_charge np (by positivity : 0≤Y^w.a*Y^w.b) numeric estimate
  rw [slow_plane_eq];exact hit
end EAC.ResultI.Weighted15.Divisor16
end
