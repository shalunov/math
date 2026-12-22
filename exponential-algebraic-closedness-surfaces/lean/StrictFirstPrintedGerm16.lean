module
public import StrictFirstPeakDeficit16
public import StrictFirstFormats16
public import ECCountFirstSourcePair16
public import ECCountFirstExplicitMask16
@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
open Set Filter Topology Algebra Polynomial Matrix Metric Real AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 EACJensen16.OldGrowth Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def onLine (w:WeightedContact V)(c:ℂ)(z:Vec 3)(B:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(s:ℂ):ℂ:=
  physicalCut (noneRows n) B f (graph (jointPhysical w (First.line c z s)))
theorem centered_val (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(z:Vec 3)(B:Rows k n)(P:LaurentRing (Jfield V) k)(s:ℂ):
    physicalValue w c (First.line c z s) B P 0=physicalValue w c z B P s:=by
  simp only [physicalValue,atom,First.phase,line_zero,show First.line c z s 0=z 0 from rfl]
theorem printed_line_read (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)
    [(coordIdeal (addClosure V)).IsPrime](v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃R>0,∀c:ℂ,∃ρ>0,∀(B:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k),
      ∃P:LaurentRing (Jfield V) k,P.coeff.support=f.coeff.support ∧∃h:Ring w,h≠0 ∧
      ∀z∈ball (Freeze15.center v) R,z 0≠0→∀s∈ball (0:ℂ) (4*ρ),atom w c z h s≠0→
        (physicalValue w c z B P=ᶠ[𝓝 s]onLine w c z B f):=by
  obtain ⟨O,on,oo,ar⟩:=physical_line_arc sf w wb v vi
  obtain ⟨U,un,_,T,_,hol,_⟩:=fixed_ring_neighborhood w v vi
  obtain ⟨R,rp,hit⟩:=line_collar (inter_mem on un);refine ⟨R,rp,?_⟩;intro c
  obtain ⟨ρ,pp,near⟩:=hit c;refine ⟨ρ,pp,?_⟩;intro B f
  obtain ⟨e,read⟩:=additive_field_equiv hq (Pivot15.additive_prime sf.1.2.1)
  let P:=changedClock e.symm k (clockMap (includeCoeffs q (noneRows n) k f))
  have supp:P.coeff.support=f.coeff.support:=by
    let g:=includeCoeffs q (noneRows n) k f
    calc P.coeff.support=(clockMap g).coeff.support:=by
           ext i;simp only [Finsupp.mem_support_iff]
           change ((mapRingHom _ (clockEquiv e.symm).toRingHom (clockMap g)).coeff i≠0)↔_
           simp only [coeff_mapRingHom];exact not_congr (map_eq_zero (clockEquiv e.symm))
         _=g.coeff.support:=clock_support g
         _=f.coeff.support:=by
           ext i;simp only [Finsupp.mem_support_iff,g,includeCoeffs,coeff_mapRingHom]
           apply not_congr;constructor
           · intro u;exact Subtype.ext (congrArg (fun b:slowField q (noneRows n)=>b.val) u)
           · intro u;rw [u,map_zero]
  obtain ⟨h,hn,vals⟩:=first_source_pair hq w e read B f (0:Presentation n k)
  refine ⟨P,supp,h,hn,?_⟩;intro z hz nz s hs nh
  have nb:∀ᶠu in 𝓝 s,atom w c z h u≠0:=(atom_analytic w c z s nz (hol _ (near z hz s hs).2).1 h).continuousAt.eventually_ne nh
  filter_upwards [nb,isOpen_ball.mem_nhds hs] with u nu hu
  let z':=First.line c z u;obtain ⟨j⟩:=ar z' (near z hz u hu).1 nz c
  have eq:= (j.read_all w c z' (k:=k)).self_of_nhds
  have ne:j.η 0 h≠0:=by rw [eq.1 h];simpa only [atom,z',line_zero,show First.line c z u 0=z 0 from rfl] using nu
  have v':= (j.physical_value w c z' B P).self_of_nhds
  rw [←centered_val w c z B P u]
  exact v'.symm.trans (vals j ne).1
end EAC.ResultI.Weighted15.Block16
end

