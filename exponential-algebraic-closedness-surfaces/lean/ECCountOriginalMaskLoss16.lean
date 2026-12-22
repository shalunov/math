module
public import ECCountPaidMaskLoss16
public import WeightedActualFirstControl16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1850000
set_option maxRecDepth 5500
open Set Filter Topology Metric MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock Block16 StrictCone StrictCone.Freeze15 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k b:ℕ}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem source_mask_loss (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(C:Rows b n)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (ord:RowBudget w A w.a){F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (Q:LaurentOver (baseRing q A) b)(ne:Q.coeff.support.Nonempty)(ab:Indep (Fin.append A C)):
    let f:=fixedMark w A (rawSlow A L.eqn);let g:=fun t z=>physicalCut A C Q (graph (restored w t z))
    ∃r>0,∀s:ℝ,0<s→s≤r→∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→(∀x,0≤χ x)→tsupport χ⊆closedBall (planeCenter v) s→
    ∀p:Presentation n k,properDepth (q:=q) A p→∀u:ℝ,0<u→∃d:ℝ,∀ᶠY:ℝ in atTop,
      fullTestedMass (vectorRead f Y) (vectorRead g Y) (fun x=>if ‖vectorRead (fixedMark w A p) Y x‖≤exp (-(d*Y^w.a)) then ENNReal.ofReal (χ x) else 0)
        ≤ENNReal.ofReal (u*(Y^w.a*Y^w.b)):=by
  intro f g
  have cb:RowBudget w C w.b:=by intro i j ne;unfold scaleWeights;split <;> first | exact w.gap.le | rfl
  obtain ⟨left,both,_,writeM,writeG,_⟩:=original_signed_rows (q:=q) w A C w.b w.a w.gap.le ord cb
  obtain ⟨a₁,ap₁,active⟩:=physical_slow_active hq sf w wb v vi A ai
  obtain ⟨a₂,ap₂,base⟩:=AffineSlice.original_firstControl hq sf w wb v vi code A ai ord L pf ker
  obtain ⟨r₁,rp₁,flux⟩:=off_mask_flux w v vi code (bothRows A) (bothRows C) both A ord
  obtain ⟨r₂,rp₂,fee⟩:=isolated_deficit_fee w v vi code (bothRows A) (bothRows C) left both
  obtain ⟨r₃,rp₃,marks⟩:=plane_marks w v vi A ord
  obtain ⟨r₄,rp₄,height⟩:=source_height_bound w v vi C cb
  obtain ⟨r₅,rp₅,us,_⟩:=source_upper_on_newton (q:=q) w v vi A C ord
  obtain ⟨r₆,rp₆,cs⟩:=source_collar w v vi
  obtain ⟨r₇,rp₇,isos⟩:=source_deficit_sets hq sf st w wb v vi A C ai sat kp kn lo hi L pf ker ord
  obtain ⟨leaf,_,jets,_⟩:=common_jet_charge_leaf hq sf st A ai sat kp kn lo hi (Fin.append A C) ab
    (fun j=>Fin.append_left A C j) (J:=Empty) (fun j=>j.elim) (fun j=>j.elim)
  have zz:(fun j:Fin b=>rowSlot q A (Fin.append A C (Fin.natAdd k j)))=(fun j=>rowSlot q A (C j)):=funext (fun j=>congrArg (rowSlot q A) (Fin.append_right A C j))
  obtain ⟨m,mp,isol⟩:=(isos leaf (fun P pn W=>zz ▸ jets P pn W)).1 Q ne
  obtain ⟨L₀,lp,bd⟩:=height Q.coeff.support ne
  let R₀:=min a₁ (min a₂ (min r₁ (min r₂ (min r₃ (min r₄ (min r₅ (min r₆ r₇)))))))
  have Rp:0<R₀:=by dsimp [R₀];positivity
  refine ⟨R₀/20,by positivity,?_⟩;intro s sp sR χ sc hc nn su p pp u up
  have bs:= (le_div_iff₀ (by norm_num:0<(20:ℝ))).mp sR
  simp only [R₀,le_min_iff] at bs
  obtain ⟨l₁,l₂,l₃,l₄,l₅,l₆,l₇,l₈,l₉⟩:=bs
  let R:=3*s;let T:=closedBall (planeCenter v) R;let U:=ball (planeCenter v) (5*R);let W:=closedBall (planeCenter v) (4*R)
  have rr:0<R:=by dsimp [R];positivity
  have suT:tsupport χ⊆T:=su.trans (closedBall_subset_closedBall (by dsimp [R];linarith:s≤R))
  have tw:T⊆W:=closedBall_subset_closedBall (by linarith : R≤4*R)
  have wu:W⊆U:=closedBall_subset_ball (by linarith:4*R<5*R)
  have tu:=tw.trans wu
  have subi {a:ℝ}(l:s*20≤a):U⊆ball (planeCenter v) a:=ball_subset_ball (by dsimp [R];linarith)
  have ltR {a:ℝ}(l:s*20≤a):R<a:=by dsimp [R];linarith
  obtain ⟨B,coords,⟨β,βp,area⟩,small⟩:=base s sp (by linarith)
  let ψ:=enclosingTest v s sp
  obtain ⟨ψs,ψc,ψn,ψt,ψone⟩:=enclosing_properties v s sp
  have one:∀x∈tsupport χ,(ψ:Plane→ℝ) x=1:=by
    intro x xm;apply ψ.one_of_mem_closedBall
    have xx:dist x (planeCenter v)≤s:=su xm;change dist x (planeCenter v)≤2*s;linarith
  let prd:=p*m
  obtain ⟨j,jp,oldUp⟩:=marks prd
  obtain ⟨h,hp,mUp⟩:=marks m
  have geo:∀ᶠY:ℝ in atTop,AnalyticOnNhd ℂ (vectorRead f Y) U ∧ AnalyticOnNhd ℂ (vectorRead g Y) U ∧
      (∀q∈U,vectorRead f Y q=0→¬vectorRead f Y=ᶠ[𝓝 q]0) ∧(∀i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j):=by
    filter_upwards [cs,active] with Y hol ac
    refine ⟨fun x hx=>(source_holomorphic (q:=q) (b:=b) w Y x hol.1 (hol.2 x (subi l₈ hx))).1 A _,fun x hx=>(source_holomorphic (q:=q) w Y x hol.1 (hol.2 x (subi l₈ hx))).2.2.1 A C Q,
      fun x hx _=>ac x (subi l₁ hx) _ (nonzero_generator L pf.ne_zero),coords Y⟩
  have geo':∀ᶠY:ℝ in atTop,AnalyticOnNhd ℂ (vectorRead f Y) U∧AnalyticOnNhd ℂ (vectorRead (fixedMark w A m) Y) U∧
      AnalyticOnNhd ℂ (vectorRead g Y) U∧(∀x∈U,vectorRead f Y x=0→¬vectorRead f Y=ᶠ[𝓝 x]0)∧
      (∀i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j)∧ContinuousOn (sourceHeight w C Q.coeff.support ne Y) T:=by
    filter_upwards [cs,geo,mUp] with Y hol data mm
    exact ⟨data.1,fun x hx=>(mm x (subi l₅ hx)).1,data.2.1,data.2.2.1,data.2.2.2,fun x hx=>
      ((source_holomorphic (q:=q) (k:=k) w Y x hol.1 (hol.2 x (subi l₈ (tu hx)))).2.1 C _ ne).continuousWithinAt⟩
  have Hlo:=bd.mono (fun Y bd x (hx:x∈tsupport χ)=>(abs_le.mp (bd x (subi l₆ (tu (suT hx))))).1)
  have stat:=fee R rr (ltR l₄).le A C _ ne m f g (writeM _) (writeM _) (writeG Q) (ltR l₉) isol U T B χ sc hc measurableSet_closedBall Subset.rfl isOpen_ball wu geo' ⟨β,βp,area⟩ (small m mp)
  have moving:=flux R rr (ltR l₃).le f g (writeM _) (writeG Q) C _ ne m p (ltR l₉) isol B isOpen_ball wu Subset.rfl geo ⟨β,βp,area⟩ χ sc hc nn suT L₀ Hlo
  let mask:=vectorRead (fixedMark w A prd)
  obtain ⟨d,dp,paid⟩:=paid_mask_loss sc hc nn ψs ψc ψn one isOpen_ball measurableSet_closedBall tu suT ψt
    (vectorRead f) (vectorRead g) mask B (fun Y=>Y^w.a) (fun Y=>Y^w.b) ((eventually_gt_atTop (1:ℝ)).mono (fun Y y=>⟨pow_pos (zero_lt_one.trans y) _,one_le_pow₀ y.le⟩))
    ((geo.and oldUp).mono (fun Y h=>⟨h.1.1,h.1.2.1,fun x hx=>(h.2 x (subi l₅ hx)).1,h.1.2.2.1⟩))
    βp jp lp (area.mono (fun Y q=>(measure_mono tw).trans q))
    (oldUp.mono (fun Y old x hx=>(old x (subi l₅ (tu hx.2))).2)) (by
      intro η ηp;obtain ⟨γ,prev⟩:=small prd (properDepth_mul pp mp) η ηp
      refine ⟨max γ 0,le_max_right ..,?_⟩;filter_upwards [prev,eventually_gt_atTop (0:ℝ)] with Y py yy
      refine (measure_mono (μ:=(B Y).area) (show T∩depthRegion U (mask Y) (exp (-max γ 0*Y^w.a)) ⊆ W∩depthRegion U (mask Y) (exp (-(γ*Y^w.a))) from ?_)).trans py
      intro x hx;refine ⟨tw hx.1,hx.2.1,hx.2.2.trans (exp_le_exp.mpr ?_)⟩
      have q:=mul_le_mul_of_nonneg_right (le_max_left γ 0) (show 0≤Y^w.a by positivity);linarith)
    ((bd.and ((us Q ne) 1 zero_lt_one)).and (eventually_gt_atTop (1:ℝ)) |>.mono (fun Y hh x hx=>scaled_cap (one_le_pow₀ hh.2.le) lp (hh.1.1 x (subi l₆ (tu (suT hx.2)))) (hh.1.2 x (subi l₇ (tu (suT hx.2))))))
    (by intro η ηp;filter_upwards [stat 1 zero_lt_one η ηp,Hlo,eventually_gt_atTop (1:ℝ)] with Y pay low big
        refine (measure_mono (μ:=(B Y).darg χ (vectorRead g Y)) (show deep (-(L₀+2)*Y^w.b) (vectorRead g Y) χ ⊆ deficitSet T (vectorRead g Y) (sourceHeight w C Q.coeff.support ne Y) (Y^w.b) 1 from ?_)).trans pay.2
        intro x hx
        have d: x∈deficitSet (tsupport χ) (vectorRead g Y) (sourceHeight w C Q.coeff.support ne Y) (Y^w.b) 1:=(deficit_payment_fields Subset.rfl low (one_le_pow₀ big.le) le_rfl).1 hx
        exact ⟨suT d.1,d.2⟩)
    moving u up
  refine ⟨d+h,?_⟩;filter_upwards [paid,mUp] with Y pm upper
  refine le_trans ?_ pm
  unfold fullTestedMass;apply ENNReal.tsum_le_tsum;intro x
  apply mul_le_mul_left;dsimp only;split_ifs with a c c
  · rfl
  · by_cases xs:x∈tsupport χ
    · exact False.elim (c (below_product w A p m (upper x (subi l₅ (tu (suT xs)))).2 a))
    · simp [image_eq_zero_of_notMem_tsupport xs]
  all_goals exact bot_le
end EAC.ResultI.Weighted15.Divisor16
end
