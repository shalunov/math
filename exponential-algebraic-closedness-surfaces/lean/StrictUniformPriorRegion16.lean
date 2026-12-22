module
public import StrictOriginalPriorRegion16
public import StrictUniformMarkRadius16
public import StrictSinglePriorGuard16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EACJensen16.OldGrowth
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.Weighted15.Leaf16
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem uniform_bank (w:WeightedContact V)(v:Vec 2)(vi:v∈w.O)(A:Rows k n)(ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃r>0,∀{m:ℕ}(f:Fin m→Polynomial (OldRing q A)),∃P:Fin m→Presentation n k,∃C≥0,
    (∀t∈ball (0:ℂ) r,t≠0→∀z∈ball v r,∀j,
      let g:=fixedMark w A (P j) t;let T:=exp (C*scale w.a (t,z));
      AnalyticAt ℂ g z ∧ ‖g z‖≤T ∧ ‖fderiv ℂ g z‖≤T/r ∧ ‖fderiv ℂ (fderiv ℂ g) z‖≤2*T/r^2) ∧
    ∀(η:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),Fits A η x→∀j,(f j).eval₂ η.toRingHom t=ambientRead A (P j) t x:=by
  classical
  obtain ⟨r,rp,bank⟩:=uniform_mark_radius w v vi A ord
  refine ⟨r,rp,?_⟩;intro m f
  choose P rd using fun j=>old_mark_rep A (f j)
  choose C cp bounds using fun j=>bank (P j)
  refine ⟨P,∑i,C i,Finset.sum_nonneg (fun i _=>cp i),?_,fun η x t ft j=>rd j η x t ft⟩
  intro t ht tn z hz j g T
  obtain ⟨an,a,b,c⟩:=bounds j t ht tn z hz
  have top:exp (C j*scale w.a (t,z))≤T:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=C) (fun i _=>cp i) (Finset.mem_univ j)) (by dsimp [scale];positivity))
  exact ⟨an,a.trans top,b.trans (by gcongr),c.trans (by gcongr)⟩

theorem uniform_prior_region (w:WeightedContact V)(v:Vec 2)(vi:v∈w.O)(A:Rows k n)(ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)
    : ∃r>0,∀(up lo:Finset (Polynomial (OldRing q A))),0∉lo→
    ∃cut:Polynomial (OldRing q A),cut≠0 ∧∃C≥0,∀t∈ball (0:ℂ) r,t≠0→
    ∀x∈ball v (r/2),∀η:OldRing q A→ₐ[ℂ]ℂ,Fits A η (reading w (t,x))→
    ∀K:ℝ,1≤K→K⁻¹≤r/2→exp (C*scale w.a (t,x))≤K→exp (C*scale w.a (t,x))/r≤K→K⁻¹≤‖cut.eval₂ η.toRingHom t‖→
    ∀y,dist y x≤1/(4*K^(lo.card+2))→∀ψ:OldRing q A→ₐ[ℂ]ℂ,Fits A ψ (reading w (t,y))→
      (∀h∈up,‖h.eval₂ ψ.toRingHom t‖≤K) ∧ ∀h∈lo,1/(2*K^(lo.card+1))≤‖h.eval₂ ψ.toRingHom t‖:=by
  classical
  obtain ⟨r,rp,ba⟩:=uniform_bank (q:=q) w v vi A ord
  refine ⟨r,rp,?_⟩;intro up lo nz
  let I:=↥(up∪lo)
  let e:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
  obtain ⟨P,C,cp,bd,read⟩:=ba (fun i=>(e i).val)
  let cut:=∏i:↥lo,i.val
  have cn:cut≠0:=Finset.prod_ne_zero_iff.mpr (fun i _ eq=>nz (eq ▸ i.property))
  refine ⟨cut,cn,C,cp,?_⟩
  intro t ht tn x hx η fits K kp kr b0 b1 low y near ψ ft
  let f(i:I):Vec 2→ℂ:=fixedMark w A (P (e.symm i)) t
  have fit(z:Vec 2)(θ:OldRing q A→ₐ[ℂ]ℂ)(good:Fits A θ (reading w (t,z)))(i:I):
      i.val.eval₂ θ.toRingHom t=f i z:=by simpa only [f,fixedMark,e.apply_symm_apply] using read θ (reading w (t,z)) t good (e.symm i)
  let pos:0<K:=zero_lt_one.trans_le kp
  have sub:ball x K⁻¹⊆ball v r:=by
    intro a ha;apply mem_ball.mpr;linarith [mem_ball.mp hx,mem_ball.mp ha,dist_triangle a x v]
  have z0:=mem_ball_self (x:=x) (inv_pos.mpr pos)
  have upper(z)(hz:z∈ball x K⁻¹)(i:I):‖f i z‖≤K:=((bd t ht tn z (sub hz) (e.symm i)).2.1).trans b0
  let pick(i:↥lo):I:=⟨i.val,Finset.mem_union_right _ i.property⟩
  let l(i:↥lo):Vec 2→ℂ:=f (pick i)
  let φ:=Polynomial.eval₂RingHom η.toRingHom t
  have matchl(i:↥lo):φ i.val=l i x:=fit x η fits (pick i)
  have dry:K⁻¹≤‖∏i,l i x‖:=by change K⁻¹≤‖φ cut‖ at low; dsimp only [cut] at low;simpa only [map_prod,matchl] using low
  have gr:=guard_collar l x K kp (fun i=>upper x z0 (pick i)) dry (fun i u hu=>
    let g:=bd t ht tn u (sub hu) (e.symm (pick i));⟨g.1.differentiableAt,g.2.2.1.trans b1⟩) y (by simpa using near)
  have ht':K≤K^(lo.card+2):=by simpa only [pow_one] using pow_le_pow_right₀ kp (show 1≤lo.card+2 by omega)
  have yi:y∈ball x K⁻¹:=by apply mem_ball.mpr;apply near.trans_lt;rw [←one_div K];apply div_lt_div_of_pos_left zero_lt_one pos;linarith
  constructor
  · intro h hh;let i:I:=⟨h,Finset.mem_union_left _ hh⟩;exact (fit y ψ ft i) ▸ upper y yi i
  · intro h hh;let i:↥lo:=⟨h,hh⟩;have eq:=fit y ψ ft (pick i); change h.eval₂ ψ.toRingHom t=l i y at eq;rw [eq];simpa using gr i
end EACJensen16.OldGrowth
end

