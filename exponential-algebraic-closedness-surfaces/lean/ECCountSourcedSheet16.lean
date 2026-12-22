module
public import ECCountSourcePair16
public import WeightedPolarContact16
@[expose] public section
noncomputable section
open EAC.ResultI.Weighted15.Block16
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n:ℕ}
theorem sourced_contact_of_parameter_sheet {V:Set (Point n)}{R:Point n→Prop}
    (U H:Rows n n)(right:U*H=1)(left:H*U=1)(slow:Set (Fin n))(proper:slow≠univ)(inh:slow.Nonempty)
    (a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(Q:BlockEquation (pairMap U '' V) slowᶜ slow)
    (saved:SourcedPair V R U P Q)
    (s:Pairs (Fin P.m) (Fin Q.m))(di:s.1.1≠s.1.2)(dj:s.2.1≠s.2.2)
    (u:Fin 2→ℝ)(g:ℂ×Vec 2→Vec n)(an:AnalyticAt ℂ g (0,imagCenter u))
    (sheet:∀ᶠw in 𝓝 (0,imagCenter u),truePair (rowFormC∘P.row) (rowFormC∘Q.row) s (g w)=w.2 ∧
      weightedLocus V U (fun i=>if i∈slow then a else b) w.1 (g w))
    (faces:∀ᶠv in 𝓝 u,realFace (rowFormC∘P.row) s.1.1 s.1.2 (g (0,imagCenter v)) ∧
      realFace (rowFormC∘Q.row) s.2.1 s.2.2 (g (0,imagCenter v))):
    SourcedContact V R:=by
  let z:=imagCenter u
  let tail:Vec 2→ℂ×Vec 2:=fun x=>(0,x)
  have ct:Continuous tail:=continuous_const.prodMk continuous_id
  have ce:Continuous (imagCenter (d:=2)):=continuous_pi fun j=>by unfold imagCenter imagScalar;fun_prop
  have loc:=ct.continuousAt (x:=z) |>.tendsto |>.eventually (an.eventually_analyticAt.and (eventually_eventually_nhds.mpr sheet))
  obtain ⟨O,of_,op,zo⟩:=mem_nhds_iff.mp loc
  have hit:∀ᶠv in 𝓝 u,imagCenter v∈O:=ce.continuousAt.tendsto.eventually (op.mem_nhds zo)
  obtain ⟨E,ef,eo,ue⟩:=mem_nhds_iff.mp (faces.and hit)
  have face1 (v:Fin 2→ℝ) (ev:v∈E):Tie P s.1.1 s.1.2 (g (0,imagCenter v)):=by
    have ff:= (ef ev).1.1
    change _ ∧ _ at ff
    exact ⟨di,by simpa only [Function.comp_apply,rowFormC_eq] using ff.1,fun i=>by simpa only [Function.comp_apply,rowFormC_eq] using ff.2 i⟩
  have face2 (v:Fin 2→ℝ) (ev:v∈E):Tie Q s.2.1 s.2.2 (g (0,imagCenter v)):=by
    have ff:= (ef ev).1.2
    change _ ∧ _ at ff
    exact ⟨dj,by simpa only [Function.comp_apply,rowFormC_eq] using ff.1,fun i=>by simpa only [Function.comp_apply,rowFormC_eq] using ff.2 i⟩
  have ieq (v:Fin 2→ℝ):imagCenter v=(fun j=>Complex.I*(v j:ℂ)):=by funext j;rfl
  let h:WeightedContact V:={
    U:=U,H:=H,right:=right,left:=left,slow:=slow,proper:=proper,nonempty:=inh,a:=a,b:=b,pos:=ap,gap:=gap,s:=g,
    O:=O,openO:=op,box:=E,openBox:=eo,realInput:=⟨u,ue⟩,inside:=fun v ev=>(ef ev).2,hol:=fun w hw=>(of_ hw).1,
    P:=P,Q:=Q,i:=s.1.1,j:=s.1.2,l:=s.2.1,r:=s.2.2,
    first:=fun v hv=>by rw [←ieq v];exact face1 v hv,
    second:=fun v hv=>by rw [←ieq v];exact face2 v hv,
    inverse:=by
      intro w ow
      have move:Tendsto (fun t:ℂ=>(t,w)) (𝓝 0) (𝓝 (tail w)):=continuousAt_id.prodMk continuousAt_const
      filter_upwards [move.eventually (of_ ow).2] with t ht
      exact ⟨by simpa [truePair,row_sub] using congrFun ht.1 0,by simpa [truePair,row_sub] using congrFun ht.1 1⟩}
  refine ⟨h,contact_onBase_of_closed h ?_,saved⟩
  intro w hw
  have move:Tendsto (fun t:ℝ=>((t:ℂ),w)) (𝓝[>] 0) (𝓝 (tail w)):=by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [tail,Complex.ofReal_zero] using ((Complex.continuous_ofReal.continuousAt (x:=0)).prodMk (continuousAt_const (y:=w))).tendsto
  exact (move.eventually (of_ hw).2).mono (fun _ hw=>hw.2)
end EAC.ResultI.Weighted15.Fan
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n:ℕ} {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
variable {E:Type} [Field E] [Algebra ℂ E]
/-- Literal source contact and base condition from the true normalized scaled
component, actual retained equations, and one dominating pair of Newton edges.
No principal avoidance certificate, analytic sheet, good contact or limiting
wall current is an input. -/
theorem sourced_physical_active_on_base {V:Set (Point n)}{R:Point n→Prop}(U H:Rows n n)(right:U*H=1)(left:H*U=1)
    (slow:Set (Fin n))(proper:slow≠univ)(inh:slow.Nonempty)(a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(B:BlockEquation (pairMap U '' V) slowᶜ slow)
    (saved:SourcedPair V R U P B)
    (q:Ideal A)[q.IsPrime][IsDiscreteValuationRing (Localization.AtPrime q)](t:A)(c:Fin n→A)
    (ord:Irreducible (algebraMap A (Localization.AtPrime q) t))(mn:q∈(Ideal.span {t}).minimalPrimes)
    (upper:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤3)
    (pr:ClosedPrime (componentImage q c))
    (act:∀x∈componentImage q c,∀s:ℂ,s≠0→weightScale (fun k=>if k∈slow then a else b) s x∈componentImage q c)
    {m k:ℕ}(e:Fin m↪Fin n)(g:Fin k↪Fin n)(aSlow:∀j,e j∈slow)(bFast:∀j,g j∉slow)
    (sa:∀j,Supported (range e) (P.row j))(sb:∀j,Supported (range g) (B.row j))
    (i j:Fin P.m)(l h:Fin B.m)
    (first:NewtonWall (supportRows e P.row) i j)
    (second:NewtonWall (supportRows g B.row) l h)
    (dom:Dominant (componentImage q c) (truePair (rowFormC∘P.row) (rowFormC∘B.row) ((i,j),(l,h))))
    (f:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]E)(fi:Function.Injective f)
    (α:ScaledChart ℂ (f∘physicalCoordinates (addClosure V) U (fun k=>if k∈slow then a else b))→ₐ[ℂ]A)
    (gen:∀j,α (chartGen _ j)=j.elim t c):
    SourcedContact V R:=by
  let S:=componentImage q c
  let w:=fun k=>if k∈slow then a else b
  let p:=supportRows e P.row
  let v:=supportRows g B.row
  letI:Nonempty (Fin P.m):=⟨i⟩
  letI:Nonempty (Fin B.m):=⟨l⟩
  have eqp:blockRow e p=rowFormC∘P.row:=blockRow_eq_rows e rfl P.row sa
  have eqv:blockRow g v=rowFormC∘B.row:=blockRow_eq_rows g rfl B.row sb
  have up:=normalized_dimension q t (fun z=>ord.ne_zero (by rw [z,map_zero])) (mn.1.2 (Ideal.mem_span_singleton_self _)) c upper
  have wa (j):w (e j)=a:=if_pos (aSlow j)
  have wb (j):w (g j)=b:=if_neg (bFast j)
  have bp:=lt_trans ap gap
  have wp (j):0<w j:=by dsimp [w];split <;>assumption
  have ind:Dominant S (fun x=>![(blockRow e p i-blockRow e p j) x,(blockRow g v l-blockRow g v h) x]):=by rw [eqp,eqv];exact dom
  have dense:=geometric_two_fan_contact pr up w wp act e p g v i j l h first second ap bp wa wb ind
  rw [eqp,eqv] at dense
  obtain ⟨s,good,u,k,an,frame,face⟩:=normalized_persistent_sheet q c t ord mn upper pr up _ _ dense
  have ds:=distinct_pairs _ _ s good
  apply sourced_contact_of_parameter_sheet U H right left slow proper inh a b ap gap P B saved s ds.1 ds.2 u k an _ face
  filter_upwards [frame] with z hz
  obtain ⟨ω,time,co⟩:=hz.2
  refine ⟨hz.1,(physical_locus_places V U w f fi _ _).mpr ⟨ω.comp α,?_⟩⟩
  intro r
  change ω (α (chartGen _ r))=deform z.1 (k z) r
  rw [gen];cases r with
  | none=>exact time
  | some j=>exact congrFun co j
end EAC.ResultI.Weighted15.Fan
open Set Filter Topology Algebra Cardinal MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n:ℕ} {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
variable {E L F:Type} [Field E] [Algebra ℂ E] [Field L] [Algebra ℂ L] [Field F] [CharZero F] [Algebra ℂ F]
theorem sourced_normalized_gauss_contact {V:Set (Point n)}{R:Point n→Prop}(U H:Rows n n)(right:U*H=1)(left:H*U=1)
    (slow:Set (Fin n))(proper:slow≠Set.univ)(inh:slow.Nonempty)(a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(B:BlockEquation (pairMap U '' V) slowᶜ slow)
    (saved:SourcedPair V R U P B)
    [Nonempty (Fin P.m)] [Nonempty (Fin B.m)] {m k:ℕ} (e:Fin m↪Fin n)(g:Fin k↪Fin n)
    (aSlow:∀j,e j∈slow)(bFast:∀j,g j∉slow)
    (sa:∀j,Supported (range e) (P.row j))(sb:∀j,Supported (range g) (B.row j))
    (sp:fullSupport (supportRows e P.row))(sq:fullSupport (supportRows g B.row))
    (θ:A→ₐ[ℂ]F) (t:A)(c:Fin n→A)
    (q:Ideal A)[q.IsPrime][IsDiscreteValuationRing (Localization.AtPrime q)](eq:RingHom.ker θ.toRingHom=q)
    (ord:Irreducible (algebraMap A (Localization.AtPrime q) t))(mn:q∈(Ideal.span {t}).minimalPrimes)
    (upper:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤3)
    (coeff:Fin n→L)(j:Polynomial L→ₐ[ℂ]F)(inj:Function.Injective j)
    (val:∀i,θ (c i)=j (Polynomial.C (coeff i)*Polynomial.X^(if i∈slow then a else b)))
    (xs:∃i,Transcendental ℂ (θ (c (e i))))(ys:∃i,Transcendental ℂ (θ (c (g i))))
    (rank:(2:Cardinal)≤trdeg ℂ (adjoin ℂ (range ((θ∘c)∘e)∪range ((θ∘c)∘g))))
    (f:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]E)(fi:Function.Injective f)
    (α:ScaledChart ℂ (f∘physicalCoordinates (addClosure V) U (fun k=>if k∈slow then a else b))→ₐ[ℂ]A)
    (integ:α.toRingHom.IsIntegral)(gen:∀j,α (chartGen _ j)=j.elim t c):
    SourcedContact V R:=by
  subst q
  let q:=RingHom.ker θ.toRingHom
  let w:=fun k=>if k∈slow then a else b
  let p:=supportRows e P.row;let v:=supportRows g B.row
  let tV:=f∘physicalCoordinates (addClosure V) U w
  have pr:=integral_component_prime q c (integral_scaled_component q tV α integ t c (mn.1.2 (Ideal.mem_span_singleton_self _)) gen)
  have act:=gauss_component_action θ c w coeff j inj val pr
  obtain ⟨s,u,ind⟩:=independent_exposed_rows p v ((θ∘c)∘e) ((θ∘c)∘g) sp sq xs ys rank
  have dom:=projected_edges θ rfl c e p g v s u ind
  rw [blockRow_eq_rows e rfl P.row sa,blockRow_eq_rows g rfl B.row sb] at dom
  exact sourced_physical_active_on_base U H right left slow proper inh a b ap gap P B saved q t c ord mn upper pr act e g aSlow bFast sa sb _ _ _ _ s.property u.property dom f fi α gen
end EAC.ResultI.Weighted15.Fan
open Set Filter Topology Algebra Cardinal MvPolynomial IsLocalRing
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15 Pivot15
variable {n:ℕ} {O:Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [IsDiscreteValuationRing O]
variable {E L:Type} [Field E] [Algebra ℂ E] [Field L] [Algebra ℂ L]
theorem sourced_physical_valuation_contact {V:Set (Point n)}{R:Point n→Prop}(U H:Rows n n)(right:U*H=1)(left:H*U=1)
    (slow:Set (Fin n))(proper:slow≠Set.univ)(inh:slow.Nonempty)(a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(B:BlockEquation (pairMap U '' V) slowᶜ slow)
    (saved:SourcedPair V R U P B)
    [Nonempty (Fin P.m)] [Nonempty (Fin B.m)] {m k:ℕ} (e:Fin m↪Fin n)(g:Fin k↪Fin n)
    (aSlow:∀j,e j∈slow)(bFast:∀j,g j∉slow)
    (sa:∀j,Supported (range e) (P.row j))(sb:∀j,Supported (range g) (B.row j))
    (sp:fullSupport (supportRows e P.row))(sq:fullSupport (supportRows g B.row))
    (f:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]E)(fi:Function.Injective f):
    let w:=fun i=>if i∈slow then a else b
    let v:=f∘physicalCoordinates (addClosure V) U w
    let A:=ScaledChart ℂ v
    let c:=fun i=>chartGen (K:=ℂ) v (some i)
    let t:=chartGen (K:=ℂ) v none
    ∀ (φ:A→ₐ[ℂ]O),Function.Injective φ→Irreducible (φ t)→
      (∀m (z:Fin m→FractionRing A),AlgebraicIndependent ℂ z→m≤3)→
      let z:=fun i=>IsLocalRing.residue O (φ (c i))
      ∀(coeff:Fin n→L)(j:Polynomial L→ₐ[ℂ]IsLocalRing.ResidueField O),Function.Injective j→
      (∀i,z i=j (Polynomial.C (coeff i)*Polynomial.X^(w i)))→
      (∃i,Transcendental ℂ (z (e i)))→(∃i,Transcendental ℂ (z (g i)))→
      ((2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (z∘e)∪range (z∘g))))→
      SourcedContact V R:=by
  intro w v A c t φ fiφ ir upper z coeff j ji pure xs ys rank
  letI:CharZero (IsLocalRing.ResidueField O):= charZero_of_injective_algebraMap (algebraMap ℂ (IsLocalRing.ResidueField O)).injective
  let p:=supportRows e P.row;let h:=supportRows g B.row
  obtain ⟨s,u,ind⟩:=independent_exposed_rows p h (z∘e) (z∘g) sp sq xs ys rank
  let ρ: A→ₐ[ℂ]IsLocalRing.ResidueField O:=(IsScalarTower.toAlgHom ℂ O _).comp φ
  let x:Fin 2→A:=![aeval c (supportPoly e (edgeDiff p s)),aeval c (supportPoly g (edgeDiff h u))]
  have xv:(fun i=>IsLocalRing.residue O (φ (x i)))=![bank p (z∘e) s,bank h (z∘g) u]:=by
    change ρ∘x=_;funext i;fin_cases i
    · exact (comp_aeval_apply c ρ _).trans (eval_supportPoly e (edgeDiff p s) (ρ∘c))
    · exact (comp_aeval_apply c ρ _).trans (eval_supportPoly g (edgeDiff h u) (ρ∘c))
  obtain ⟨θ,red,mn,_,dv,ord,_⟩:=Gauss.normalized_etale φ fiφ t ir x (xv ▸ ind) upper
  let N:=NormRing ℂ A;let ι:=normInclude (K:=ℂ) (R:=A);let Q:=RingHom.ker θ.toRingHom
  letI:Q.IsPrime:=RingHom.ker_isPrime _;letI:IsDiscreteValuationRing (Localization.AtPrime Q):=dv
  letI:Algebra.FiniteType ℂ N:=normalized_finiteType
  have integ:ι.toRingHom.IsIntegral:=fun y=>Algebra.IsIntegral.isIntegral (R:=A) (A:=integralClosure A (FractionRing A)) y
  have bound (m) (y:Fin m→N) (hi:AlgebraicIndependent ℂ y):m≤3:=
    upper _ _ (hi.map' (f:=(normalizationOver ℂ A).val) Subtype.val_injective)
  have ze:θ∘(ι∘c)=z:=funext (fun i=>red (c i))
  refine sourced_normalized_gauss_contact U H right left slow proper inh a b ap gap P B saved e g aSlow bFast sa sb sp sq θ (ι t) (ι∘c) Q rfl ord mn bound coeff j ji ?_ ?_ ?_ ?_ f fi ι integ ?_
  · intro i;exact (red _).trans (pure i)
  · change ∃i,Transcendental ℂ ((θ∘(ι∘c)) (e i));rwa [ze]
  · change ∃i,Transcendental ℂ ((θ∘(ι∘c)) (g i));rwa [ze]
  · rwa [ze]
  · intro i;cases i <;>rfl
end EAC.ResultI.Weighted15.Fan
open Set Polynomial Algebra Cardinal IsLocalRing
open scoped Classical
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15 Weighted15.Fan Return14
variable {n:ℕ} {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
theorem sourced_polar_rows_contact {V:Set (Point n)}{R:Point n→Prop}(U H:Rows n n)(right:U*H=1)(left:H*U=1)
    (slow:Set (Fin n))(proper:slow≠Set.univ)(inh:slow.Nonempty)(a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(B:BlockEquation (pairMap U '' V) slowᶜ slow)
    (saved:SourcedPair V R U P B)
    [Nonempty (Fin P.m)] [Nonempty (Fin B.m)] {m k:ℕ} (e:Fin m↪Fin n)(g:Fin k↪Fin n)
    (aSlow:∀j,e j∈slow)(bFast:∀j,g j∉slow)
    (sa:∀j,Supported (range e) (P.row j))(sb:∀j,Supported (range g) (B.row j))
    (sp:fullSupport (supportRows e P.row))(sq:fullSupport (supportRows g B.row))
    (f:CoordRing (addClosure V)→ₐ[ℂ]FractionRing D)(fi:Function.Injective f)
    (π:D)(irr:Irreducible π)(deg:trdeg ℂ D≤2)(c:Fin n→D):
    let w:=fun i=>if i∈slow then a else b
    (∀i,algebraMap D (FractionRing D) (c i)=(algebraMap D _ π)^w i*linearRows U (f∘variableAt _) i)→
    (∃i,IsLocalRing.residue D (c (e i))≠0)→(∃i,IsLocalRing.residue D (c (g i))≠0)→
    let z:=fun i=>coeffMap D (IsLocalRing.residue D (c i))*fibreVar D^(w i)
    ((2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (z∘e)∪range (z∘g))))→
    SourcedContact V R:=by
  intro w rep xs ys z rank
  let v:=changeTime f π∘physicalCoordinates (addClosure V) U w
  let R:=ScaledChart ℂ v;let O:=DivRing D
  obtain ⟨p,pi,clock,ev⟩:=dilation_lift (addClosure V) f U w π c rep
  obtain ⟨dv,_,uniform⟩:=gauss_DVR D π irr
  letI:IsDiscreteValuationRing O:=dv
  let φ:R→ₐ[ℂ]O:=(IsScalarTower.toAlgHom ℂ D[X] O).comp p
  have inj:Function.Injective φ:=(FaithfulSMul.algebraMap_injective D[X] O).comp pi
  have time:Irreducible (φ (chartGen v none)):=by change Irreducible (algebraMap D[X] O (p _));rwa [clock]
  let v0:=fun i=>IsLocalRing.residue O (φ (chartGen v (some i)))
  have eq (i):v0 i=z i:=by
    change algebraMap D[X] (cut D).ResidueField (p (chartGen v (some i)))=_
    rw [ev,map_mul,map_pow];exact congrArg (·*fibreVar D^(w i)) (coeffMap_res (D:=D) (c i)).symm
  have pos (i):0<w i:=by dsimp only [w];split;exact ap;exact ap.trans gap
  apply sourced_physical_valuation_contact U H right left slow proper inh a b ap gap P B saved e g aSlow bFast sa sb sp sq
    (changeTime f π) (changeTime_inj f fi π irr.ne_zero) φ inj time (rank_bound (D:=D) (B:=R) p pi deg)
    (fun i=>IsLocalRing.residue D (c i)) (fibreAlg (D:=D)) (fibre_inj D)
  · intro i;exact (eq i).trans (fibreAlg_monomial _ _).symm
  · obtain ⟨i,ne⟩:=xs;refine ⟨i,?_⟩;change Transcendental ℂ (v0 (e i));rw [eq];exact nonconstant_dilation (pos (e i)) _ ne
  · obtain ⟨i,ne⟩:=ys;refine ⟨i,?_⟩;change Transcendental ℂ (v0 (g i));rw [eq];exact nonconstant_dilation (pos (g i)) _ ne
  · change (2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (v0∘e)∪range (v0∘g)));rwa [funext eq]
end EAC.ResultI.Pivot15.Gauss
end


