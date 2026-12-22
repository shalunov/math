module
public import StrictRawValuationContact16
@[expose] public section
noncomputable section
open Set Filter Topology Metric ComplexConjugate
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
variable {n m:ℕ}
abbrev Mat (d:ℕ):=Fin d→Fin d→ℂ
def proj (z:Vec n):Mat n:=fun i j=>z i*conj (z j)/(‖z‖:ℂ)^2
def projective (n:ℕ):Set (Mat n):=proj '' sphere (0:Vec n) 1
theorem proj_cont {z:Vec n}(ne:z≠0):ContinuousAt proj z:=by
  apply continuousAt_pi.mpr;intro i
  apply continuousAt_pi.mpr;intro j
  exact ((continuous_apply i).continuousAt.mul (Complex.continuous_conj.continuousAt.comp (continuous_apply j).continuousAt)).div
    ((Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).pow 2)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ne)))
theorem proj_scale (c:ℂ)(nz:c≠0)(z:Vec n):proj (c • z)=proj z:=by
  funext i j;change (c*z i)*conj (c*z j)/(‖c • z‖:ℂ)^2=_
  rw [map_mul,norm_smul,Complex.ofReal_mul,mul_pow]
  have v:(‖c‖:ℂ)^2=c*conj c:=(Complex.mul_conj' c).symm
  rw [v];unfold proj
  rw [show c*z i*(conj c*conj (z j))=(c*conj c)*(z i*conj (z j)) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero nz ((map_ne_zero _).mpr nz))
theorem proj_mem {z:Vec n}(ne:z≠0):proj z∈projective n:=by
  let c:ℂ:=((‖z‖⁻¹:ℝ):ℂ)
  have cn:c≠0:=Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr ne))
  refine ⟨c • z,?_,proj_scale c cn z⟩
  rw [mem_sphere_zero_iff_norm];rw [norm_smul];simp [c,norm_ne_zero_iff.mpr ne,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
theorem compact_projective (n:ℕ):IsCompact (projective n):=by
  apply (isCompact_sphere (0:Vec n) 1).image_of_continuousOn
  intro z hz;apply (proj_cont _).continuousWithinAt
  intro e;subst z;simpa [mem_sphere_zero_iff_norm] using hz
def normal (a:Fin n)(M:Mat n):Vec n:=fun i=>M i a/M a a
theorem pivot_iff {z:Vec n}{a:Fin n}:proj z a a≠0 ↔ z a≠0:=by
  constructor
  · exact fun h t=>h (by simp [proj,t])
  · intro h
    have nz:z≠0:=fun e=>h (congrFun e a)
    exact div_ne_zero (mul_ne_zero h ((map_ne_zero _).mpr h)) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)))
theorem read_normal (a:Fin n)(z:Vec n)(h:z a≠0):
    normal a (proj z)=fun i=>z i/z a:=by
  have nz:z≠0:=fun e=>h (congrFun e a)
  have hn:(‖z‖:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)
  have hc:conj (z a)≠0:=(map_ne_zero _).mpr h
  funext i;unfold normal proj;field_simp
theorem exists_pivot {M:Mat n}(hm:M∈projective n):∃a,M a a≠0:=by
  obtain ⟨z,hz,rfl⟩:=hm;by_contra! all
  have zero:z=0:=funext (fun i=>by by_contra h;apply (pivot_iff.mpr h);exact all i)
  subst z;simpa [mem_sphere_zero_iff_norm] using hz
theorem reconstruct {M:Mat n}(hm:M∈projective n){a:Fin n}(nz:M a a≠0):proj (normal a M)=M:=by
  obtain ⟨z,_,rfl⟩:=hm;have ha:=pivot_iff.mp nz
  rw [read_normal _ _ ha]
  have eq:(fun i=>z i/z a)=(z a)⁻¹ • z:=by funext i;simp [div_eq_mul_inv,mul_comm]
  rw [eq,proj_scale _ (inv_ne_zero ha)]
theorem normal_cont (a:Fin n){M:Mat n}(nz:M a a≠0):ContinuousAt (normal a) M:=by
  apply continuousAt_pi.mpr;intro i
  change ContinuousAt (fun N : Mat n=>N i a/N a a) M
  exact (show Continuous (fun N : Mat n=>N i a) by fun_prop).continuousAt.div (show Continuous (fun N : Mat n=>N a a) by fun_prop).continuousAt nz
def hom (x:Vec n):Vec (n+1):=Fin.cons 1 x
theorem hom_ne (x:Vec n):hom x≠0:=fun h=>one_ne_zero (congrFun h 0)
theorem hom_cont {n:ℕ}:Continuous (@hom n):=by
  apply continuous_pi;intro i;refine Fin.cases ?_ (fun j=>?_) i
  · exact continuous_const
  · exact continuous_apply j
def graphPoint (B:Rows m n)(x:Vec n):Mat (n+1)×Mat (m+1):=(proj (hom x),proj (hom (addMap B x)))
def graphClosure (S:Set (Vec n))(B:Rows m n):=closure (graphPoint B '' S)
theorem graph_cont (B:Rows m n):Continuous (graphPoint B):=by
  have ac:Continuous (addMap B):=by
    have h:(fun x:Vec n=>StrictCone.integralRows B x)=addMap B:=funext (StrictCone.integralRows_apply B)
    rw [←h];exact (StrictCone.integralRows B).toContinuousLinearMap.continuous
  apply continuous_iff_continuousAt.mpr;intro x
  exact ((proj_cont (hom_ne x)).comp hom_cont.continuousAt).prodMk (((proj_cont (hom_ne (addMap B x))).comp hom_cont.continuousAt).comp (ac.continuousAt (x:=x)))
theorem compact_graph (S:Set (Vec n))(B:Rows m n):IsCompact (graphClosure S B):=by
  let A:=projective (n+1) ×ˢ projective (m+1)
  have c:IsCompact A:=(compact_projective _).prod (compact_projective _)
  apply c.of_isClosed_subset isClosed_closure (closure_minimal ?_ c.isClosed)
  rintro _ ⟨x,_,rfl⟩;exact ⟨proj_mem (hom_ne _),proj_mem (hom_ne _)⟩
end EAC.ResultI.Weighted15.BiProjective16
end
