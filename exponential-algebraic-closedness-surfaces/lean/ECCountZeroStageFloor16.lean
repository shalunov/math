module
public import ECCountPolynomialFloor16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Metric MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15
variable {n:ℕ}{V:Set (Point n)}
theorem zero_stage_floor (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (p:Polynomial (CoordRing (addClosure V)))(pn:p≠0):
    ∃U:Set (Vec 2),IsOpen U ∧ imagCenter v∈U ∧∃m:ℕ,∃f:BP 2,f≠0 ∧∀y∈U,MvPolynomial.eval y f≠0→
      ∀ᶠt:ℂ in 𝓝[≠] 0,‖t‖^m<‖clockRead (addClosure V) p t (restored w t y)‖:=by
  obtain ⟨F,nF,h,er⟩:=clockRead_witness sf w base v vi p pn
  obtain ⟨l,u,au,he⟩:=clockRead_pole w v vi h
  obtain ⟨k,f,nf,fl⟩:=polynomial_floor F nF
  let C:=‖u (center v)‖+1
  have cp:0<C:=by dsimp [C];positivity
  have bd:∀ᶠz in 𝓝 (center v),‖u z‖<C:=au.continuousAt.norm.eventually (gt_mem_nhds (by dsimp [C];linarith))
  obtain ⟨O,eo,oo,centerO⟩:=_root_.mem_nhds_iff.mp (er.and (he.and bd))
  let U: Set (Vec 2):=(fun x:Vec 2=>Fin.cons (α:=fun _:Fin 3=>ℂ) 0 x) ⁻¹' O
  have cont:Continuous (fun x:Vec 2=>Fin.cons (α:=fun _:Fin 3=>ℂ) 0 x):=by apply continuous_pi;intro i;cases i using Fin.cases with
                                                                                     | zero=>exact continuous_const
                                                                                     | succ j=>exact continuous_apply j
  have ident: Fin.cons (α:=fun _:Fin 3=>ℂ) 0 (imagCenter v)=center v:=by
    ext i;cases i using Fin.cases with
    | zero=>exact (boundaryInclusion_head ..).symm
    | succ j=>exact (boundaryInclusion_tail ..).symm
  refine ⟨U,oo.preimage cont,show imagCenter v∈U by change Fin.cons _ _∈O;rw [ident];exact centerO,k+l+1,f,nf,?_⟩
  intro y hy yn
  let z(t:ℂ):Vec 3:=Fin.cons t y
  have ct:Continuous z:=by apply continuous_pi;intro i;cases i using Fin.cases with
                             | zero=>exact continuous_id
                             | succ j=>exact continuous_const
  have neO:∀ᶠt:ℂ in 𝓝 0,z t∈O:=ct.continuousAt.eventually (oo.mem_nhds hy)
  let c:=‖MvPolynomial.eval y f‖/2
  have pos:0<c:=half_pos (norm_pos_iff.mpr yn)
  have small:∀ᶠt:ℂ in 𝓝 0,‖t‖<c/C:=by
    filter_upwards [ball_mem_nhds (0:ℂ) (div_pos pos cp)] with t ht
    simpa only [mem_ball,dist_zero_right] using ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds neO,mem_nhdsWithin_of_mem_nhds (fl y yn),mem_nhdsWithin_of_mem_nhds small,self_mem_nhdsWithin] with t ht low hs nt
  have nz:t≠0:=nt
  obtain ⟨ev,eh,ub⟩:=eo ht
  let rp:=clockRead (addClosure V) p t (restored w t y)
  let rh:=clockRead (addClosure V) h t (restored w t y)
  have prod:MvPolynomial.eval (z t) F=rp*rh:=ev nz
  have bound:‖t‖^l*‖rh‖≤C:=by
    have ex:t^l*rh=u (z t):=eh nz
    rw [←norm_pow,←norm_mul,ex];exact ub.le
  change c*‖t‖^k≤_ at low
  rw [prod,norm_mul] at low
  have ca:C*‖t‖<c:=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp hs
  have mult:c*‖t‖^(k+l)≤‖rp‖*C:=calc
    _=(c*‖t‖^k)*‖t‖^l:=by rw [pow_add];ring
    _≤(‖rp‖*‖rh‖)*‖t‖^l:=by gcongr
    _≤‖rp‖*C:=by rw [mul_assoc,mul_comm ‖rh‖];gcongr
  apply (mul_lt_mul_iff_left₀ cp).mp
  calc
    ‖t‖^(k+l+1)*C=‖t‖^(k+l)*(C*‖t‖):=by rw [pow_succ];ring
    _<‖t‖^(k+l)*c:=mul_lt_mul_of_pos_left ca (pow_pos (norm_pos_iff.mpr nz) _)
    _≤‖rp‖*C:=by rwa [mul_comm _ c]
end EAC.ResultI.Weighted15.Block16
end
