module
public import OrdinaryFullMatrix16
public import StrictRealizedOffWall16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff ComplexConjugate CompactlySupported
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d e:ℕ} {W:Set (Point (n+1))} {L:Layout W d} {S:Set (Vec p)} {π:Vec p→L[ℂ]Vec 3}
variable {U:Ultrafilter ℕ}{C:Catalogue L}{A:Rows 2 (n+1)}{R:Branch p (n+1)}{B:TraceBank S π}
def GramBank.diag (G:GramBank U C A R B)(i:Fin p):Vec p→ℝ:=G.D (.inl (i,i,(0:Fin 4)))
theorem coord_form (M:Fin p→Fin p→ℂ)(i j:Fin p):
    Weighted15.rowForm M (rowVector (projRow i)) (rowVector (projRow j))=M i j:=by
  simp only [Weighted15.rowForm,rowVector,proj_axis_eq,apply_ite,map_zero,map_one];simp [ite_mul,mul_ite]
theorem GramBank.diag_eq (G:GramBank U C A R B)(pr:ClosedPrime S)(up:¬AtLeast S id 4)(m:Model W e)(i:Fin p):
    ∀ᵐx ∂G.μ,G.M i i x=(G.diag i x:ℂ):=by
  have eq:=G.obs_form pr up m (.inl (i,i,(0:Fin 4)))
  change (fun x=>Weighted15.rowForm (fun u v=>G.M u v x) (rowVector (projRow i)) (rowVector (projRow i)))=ᵐ[G.μ] _ at eq
  filter_upwards [eq] with x hx;exact (coord_form _ i i).symm.trans hx
theorem GramBank.minor (G:GramBank U C A R B)(pr:ClosedPrime S)(up:¬AtLeast S id 4)(m:Model W e)(i j:Fin p):
    ∀ᵐx ∂G.μ,0≤G.diag i x ∧ 0≤G.diag j x ∧ ‖G.M i j x‖^2≤G.diag i x*G.diag j x:=by
  filter_upwards [G.full_positive pr up m,G.diag_eq pr up m i,G.diag_eq pr up m j] with x hx hi hj
  refine ⟨G.positive _ _,G.positive _ _,?_⟩
  have ed:=row_gram (fun a b=>G.M a b x) hx (rowVector (projRow i)) (rowVector (projRow j))
  simpa only [coord_form,hi,hj,Complex.ofReal_re] using ed
theorem GramBank.hermitian (G:GramBank U C A R B)(pr:ClosedPrime S)(up:¬AtLeast S id 4)(m:Model W e):
    ∀ᵐx ∂G.μ,∀i j,G.M j i x=conj (G.M i j x):=by
  filter_upwards [G.full_positive pr up m] with x hx;intro i j
  simpa only [coord_form] using row_hermitian (fun a b=>G.M a b x) hx (rowVector (projRow i)) (rowVector (projRow j))
theorem GramBank.covariance (G:GramBank U C A R B)(i j:Fin p)(g:C_c(Vec p,ℝ))(a:ℝ)(ap:0<a):
    (∫x,(g x:ℂ)*G.M i j x ∂G.μ)=(a^4:ℝ) • ∫x,(g ((a:ℂ) • x):ℂ)*G.M i j x ∂G.μ:=by
  let f:=fun x=>(g x:ℂ)
  let b:=scaleCC g a ap
  have t (k:Fin 4):(∫x,(g x:ℂ) ∂G.ν (.inl (i,j,k)))=(a^4:ℝ) • ∫x,(b x:ℂ) ∂G.ν (.inl (i,j,k)):=by
    rw [integral_complex_ofReal,integral_complex_ofReal,G.scale (.inl (i,j,k)) g a ap,Complex.real_smul,Complex.ofReal_mul];rfl
  rw [G.matrix_eval i j (fun x=>(g x:ℂ)) (Complex.continuous_ofReal.comp g.continuous) (g.hasCompactSupport.comp_left Complex.ofReal_zero)]
  change _=(a^4:ℝ) • ∫x,(b x:ℂ)*G.M i j x ∂G.μ
  rw [G.matrix_eval i j (fun x=>(b x:ℂ)) (Complex.continuous_ofReal.comp b.continuous) (b.hasCompactSupport.comp_left Complex.ofReal_zero),Finset.smul_sum]
  apply Finset.sum_congr rfl;intro k _;rw [t k];simp only [Complex.real_smul];ring
theorem ordinary_off_wall {X:Set (Vec (n+1))}(C:Catalogue L)(m:Model W e)(ih:Fin d)(late:(U:Filter ℕ)≤atTop)
    (simpWalls:Set.InjOn (fun f:Cut d=>f.ker) C.walls)(pr:ClosedPrime X)(up:¬AtLeast X id 3)
    (cone:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    {π:Vec (n+1)→L[ℂ]Vec 2}(B:TraceBank X π)(cl:CycleClosed (cylinder X) (cylProjection π))
    (T:TraceBank (cylinder X) (cylinderLinear π))(A:Rows 2 (n+1)){j:Branch d (n+1)}(jf:j∈L.jets)(jp:j.range=(realRows A).ker)(v:WeightCone (n+1)):
    ∃G:GramBank U C A (timeShear v) T,
      ZeroWallCurvature G.μ (G.diag 0) ∧ ∀h,RowClosed (G.μ.restrict {x|timeIm x≠0}) (fun i=>G.M i h):=by
  have con:∀c:ℂ,c≠0→∀x∈cylinder X,c • x∈cylinder X:=fun c nz x hx=>cone (tailVec x) hx c nz
  obtain ⟨G⟩:=actual_gramBank (cylinder_prime pr) (cylinder_dim_upper up) con C A (timeShear v) T U late
  have E:=G.entryMeans (cylinder_prime pr) (cylinder_dim_upper up) m
  have eq:⇑(cylinderLinear π)=cylProjection π:=funext (cylinderLinear_apply π)
  rw [eq] at E
  refine ⟨G,C.off_wall m ih late simpWalls pr up cone no B cl A jf jp v G.μ G.M G.localM G.diag (fun i=>G.localD _) (G.diag_eq (cylinder_prime pr) (cylinder_dim_upper up) m) (G.minor (cylinder_prime pr) (cylinder_dim_upper up) m) (c:=4) (by norm_num) E⟩
end EAC.ResultI.StrictCone.Newton16
end
