module
public import OrdinaryComplexNormals16
public import StrictOrdinaryCoefficient16
public import StrictCompactContactStrip16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Ordinary16 Toric16.General16 Normal14 Density
variable {d:ℕ} {W:Set (Point (d+2))} {X:Set (Vec (d+2))}
/-- A thin complex rectangle in the physical quotient really lies in the
thick complex chart. This keeps the available imaginary area independent
of the normal width. -/
theorem thin_in_ball (a:WeightCone 2){r w:ℝ}(rp:0<r)(wr:w<r/2):
    baseStrip 2 w (ball a (r/2))⊆ball (imaginaryBase a) r:=by
  intro z hz;obtain ⟨re,im⟩:=(strip_read ..).mp hz
  apply (dist_pi_lt_iff rp).mpr;intro i
  have iv:=((dist_pi_lt_iff (by linarith:0<r/2)).mp im) i
  rw [Real.dist_eq] at iv
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  simpa [imaginaryBase] using add_lt_add ((re i).trans_lt wr) iv |>.trans_le (show r/2+r/2≤r from by linarith)
def commonQ {n:ℕ}{W:Set (Point n)}{L:Layout W d}(C:Catalogue L)(A:Rows 2 n)(i:Occupied C.occ):=
    quotientMap L.frame i.val.2.val (rowMap (A 0)) (rowMap (A 1))
/-- The actual chosen positive coefficient is bounded below on all thin
rectangles of one displaced holomorphic leaf, for every sufficiently small
width. No limiting current, Jacobian guess or assumed strip positivity. -/
theorem Catalogue.displaced_lower {L:Layout W d}(C:Catalogue L)(m:Model W d)(ih:Fin d)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(gd:GoodDirection W X)(D:Set (WeightCone (d+2)))(den:Dense D):
    ∃(A:Rows 2 (d+2))(O:Set (Vec 2))(s:Vec 2→Vec (d+2)), Indep A ∧ Dominant X (addMap A) ∧ IsOpen O ∧ BranchOver X A O s ∧
    ∃i:Occupied C.occ,i.val.2.val.range=(realRows A).ker ∧ ∃v∈D,∃a:WeightCone 2,∃r h c:ℝ,0<r ∧ 0<h ∧ 0<c ∧
    ∀ᶠε:ℝ in 𝓝[>] 0,∀y∈baseStrip 2 (h*ε) (ball a (r/2)),∀t∈ball (1:ℂ) r,
    t.re≠0 ∧ shiftBase A v y t∈O ∧ chartAt A s v y t≠0 ∧ integralRows A (displaced A s v y t)=y ∧
    c/ε^2≤C.coefficient i (commonQ C A i) ε (realVector (displaced A s v y t)):=by
  obtain ⟨A,O,s,hi,dom,oo,br,σ,j,jf,pos,plane,c,pc,rc,boxes⟩:=C.positive_displaced_box m ih hx dim gd D den
  let i:Occupied C.occ:=⟨(⟨σ,c,pc⟩,⟨j,jf⟩),pos⟩
  have a0:realRows L.frame (j c)∈patch C.walls i.val.1.val:=by rw [L.onto j jf];exact pc
  obtain ⟨η,h,b,ep,hp,bp,lower⟩:=C.coefficient_interior i (commonQ C A i) a0
  obtain ⟨v,vd,a,r,rp,slab⟩:=boxes η ep
  refine ⟨A,O,s,hi,dom,oo,br,i,plane,v,vd,a,r,h/2,b,rp,by linarith,bp,?_⟩
  have t0:Tendsto (fun ε:ℝ=>(h/2)*ε) (𝓝[>]0) (𝓝 0):=by
    simpa using (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id): Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 ((h/2)*0)))
  filter_upwards [t0.eventually_lt_const (by linarith:0<r/2),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ep),self_mem_nhdsWithin] with ε w eη (e0:0<ε)
  intro y hy t ht
  obtain ⟨tn,op,zn,inBall,eq⟩:=slab y (thin_in_ball a rp w hy) t ht
  refine ⟨tn,op,zn,eq,lower ε e0 eη _ inBall ?_⟩
  let z:=realVector (displaced A s v y t)
  have ex:commonQ C A i z=((y 0).re,(y 1).re):=by
    rw [commonQ,read_quotient,show i.val.2.val=j from rfl,chosen_projected _ _ _ plane,rows_re,eq];rfl
  rw [show realVector _=z from rfl,ex,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  have bd:∀l,|(y l).re|≤(h/2)*ε:=((strip_read ..).mp hy).1
  constructor <;>first|exact (bd 0).trans_lt (by nlinarith)|exact (bd 1).trans_lt (by nlinarith)
end EAC.ResultI.StrictCone.Newton16
end
