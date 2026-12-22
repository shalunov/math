module
public import StrictFirstUpperTerms16
public import StrictFirstPhysicalDeficit16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Matrix Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def UpperTrack (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(R:ℝ)(c:ℂ)(S:Finset (Row k))(g:Vec 3→ℂ→ℂ):Prop:=
  ∀ε>0,∀ᶠt:ℂ in 𝓝[≠]0,∀z∈ball (Freeze15.center v) R,z 0=t→∀H:ℝ,(∀i∈S,(First.phase w c z A i 0).re≤H)→
      ‖g z 0‖≤exp (H+ε*lineScale w.a t)
theorem original_first_upper (sf:Surface V)(w:WeightedContact V)(wb:w.onBase)
    (A:Rows k n)(ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃R>0,∀c:ℂ,(∀f:LaurentOver (baseRing q (noneRows n)) k,UpperTrack w v A R c f.coeff.support (fun z=>onLine w c z A f)) ∧
      ∀P:LaurentRing (Jfield V) k,UpperTrack w v A R c P.coeff.support (fun z=>clearedLine w c z A P):=by
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨R,rp,col⟩:=first_collar w v vi A ord
  obtain ⟨O,on,_,ar⟩:=physical_line_arc sf w wb v vi
  obtain ⟨l,lp,mem⟩:=Metric.mem_nhds_iff.mp on
  let r:=min R l;refine ⟨r,lt_min rp lp,?_⟩;intro c
  obtain ⟨ρ,pp,_,bd,_⟩:=col c
  have bounds(p:Ring w):∃D>0,∀z∈ball (Freeze15.center v) r,z 0≠0→‖z 0‖≤1→‖atom w c z p 0‖≤exp (D*lineLog z):=by
    obtain ⟨D,dp,up⟩:=bd p;exact ⟨D,dp,fun z hz nz sm=>(up z (ball_subset_ball (min_le_left ..) hz) nz sm 0 (mem_ball_self pp)).1⟩
  have inside(z)(hz:z∈ball (Freeze15.center v) r)(nt:z 0≠0):jointPhysical w (First.line c z 0)∈addClosure V:=by
    obtain ⟨j⟩:=ar z (mem (ball_subset_ball (min_le_right ..) hz)) nt c;exact j.physical.self_of_nhds.1
  constructor
  · intro f ε ep;filter_upwards [expBank_upper w A v c bounds f.coeff.support (regTerm w f) ε ep,self_mem_nhdsWithin] with t upper nz
    intro z hz et H h;rw [print_bank w c z A f 0 (inside z hz (et ▸ nz))];exact upper z hz et H h
  · intro P ε ep;filter_upwards [expBank_upper w A v c bounds P.coeff.support (resTerm w P) ε ep,self_mem_nhdsWithin] with t upper nz
    intro z hz et H h;rw [residual_bank w c z A P 0 (inside z hz (et ▸ nz))];exact upper z hz et H h
end EAC.ResultI.Weighted15.Block16
end
