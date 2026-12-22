module
public import ECCountAdditiveLaurentDense16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology Metric MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Return14 Normal14 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def additiveRep (a:baseRing q (noneRows n)):BP n:=rename (Sum.elim id Fin.elim0) (slotPoly (noneRows n) a)
theorem additiveRep_read (p:Point n)(a:baseRing q (noneRows n)):eval p.1 (additiveRep a)=eval (EAC.joint (noneRows n) p) (slotPoly (noneRows n) a):=by
  rw [additiveRep,eval_rename];have eq:(p.1∘Sum.elim id Fin.elim0)=EAC.joint (noneRows n) p:=by funext j;rcases j with j|j;rfl;exact j.elim0
  rw [eq]
theorem true_slow_germ (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(ai:Indep A):
    ∃r>0,∀t∈ball (0:ℂ) r,t≠0→∀x∈ball (imagCenter v) r,
    ∀Q:LaurentOver (baseRing q (noneRows n)) k,Q≠0→¬fixedMark w A (rawSlow A Q) t=ᶠ[𝓝 x]0:=by
  obtain ⟨r,rp,sheet⟩:=original_sheet_box sf w wb v vi
  refine ⟨r,rp,?_⟩;intro t ht nt x hx Q nz van
  let X:=restored w t
  have whole:=sheet t ht nt
  have ax:∀i,AnalyticAt ℂ (fun z=>X z i) x:=analyticAt_pi_iff.mp (whole x hx).2.1
  have ins:∀ᶠz in 𝓝 x,X z∈addClosure V:=by filter_upwards [isOpen_ball.mem_nhds hx] with z hz;exact (whole z hz).1
  let D(i:Fin 2):BP n:=∑j,C ((rowRead w i j:ℂ)*t^scaleWeights w j)*rowPolynomial (w.U j)
  have rr(i): (fun z=>eval (X z) (D i))=ᶠ[𝓝 x](fun z=>z i):=by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact (parameter_poly w t nt z i).trans ((whole z hz).2.2 i)
  let a(r:Row k):BP n:=additiveRep (Q.coeff r)
  have vr:∀ᶠz in 𝓝 x,∑r∈Q.coeff.support,eval (X z) (a r)*chi r (expo (addMap A (X z)))=0:=by
    filter_upwards [van] with z yes
    have zd:physicalCut (noneRows n) A Q (graph (X z))=0:=(rawSlow_read A Q (X z) t).symm.trans yes
    unfold physicalCut at zd
    convert zd using 1
    apply Finset.sum_congr rfl;intro i hi
    rw [show eval (X z) (a i)=_ from additiveRep_read (graph (X z)) (Q.coeff i)]
    congr 2;exact (congrArg Prod.snd (graph_map A (X z))).symm
  have all:=affine_laurent_dense sf A ai x X ax ins D rr Q.coeff.support a vr
  have non:Q.coeff.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (fun e=>nz (AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp e)))
  obtain ⟨i,hi⟩:=non
  obtain ⟨s,sm,nc⟩:=physical_nonzero hq sf.1.1 (noneRows n) (Q.coeff i) (Finsupp.mem_support_iff.mp hi)
  apply nc
  rw [←additiveRep_read s (Q.coeff i)]
  exact all s.1 (fun f hf h=>h s sm) i hi
theorem nonzero_generator {hq:Generic V q}{hc:ClosedG V}{A:Rows k n}{F:LaurentRing (slowField q (noneRows n)) k}
    (L:PhysicalGenerator hq hc (noneRows n) A F)(nz:F≠0):L.eqn≠0:=by
  intro vanish
  have eq:=L.numerator
  rw [vanish,map_zero] at eq
  have um:IsUnit (AddMonoidAlgebra.single (0:Row k) (algebraMap _ (slowField q (noneRows n)) L.mul)):=unit_single' _ (by
    intro eq;apply L.mul_ne;apply Subtype.ext;exact congrArg (fun z:slowField q (noneRows n)=>z.val) eq)
  exact (mul_ne_zero um.ne_zero nz) eq.symm
end EAC.ResultI.Weighted15.Block16
end
