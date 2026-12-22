module
public import ECCountValuedDisplacement16
public import StrictActualValuedSeed16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP Tropical
variable {n d:ℕ} {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem ValuedSeed.visible {Γ:Set (Space n)} {r:Space n} {f:E→ₗ[ℝ]Space n} {O:Set E}
    (D:ValuedSeed Γ r f O) (N:Space n→L[ℝ]Space d) (onto:Function.Surjective (N.toLinearMap.comp f)):
    ∃z:Space n,∀A:ℝ,0≤A→z+A • r∈visibleLocus Γ N:=by
  classical
  obtain ⟨z,s,sp,Q,qo,⟨b,bq⟩,_,incl⟩:=D
  let L: E→L[ℝ]Space d :=(N.toLinearMap.comp f).toContinuousLinearMap
  have lo:IsOpenMap L:=L.isOpenMap onto
  refine ⟨z,fun A ap ε ep=>?_⟩
  let u:=z+A • r
  let g(t:ℝ)(x:E):=u+t • r+(t*s) • f x
  have l:Tendsto (fun t=>g t b) (𝓝 (0:ℝ)) (𝓝 u):=by
    have cont:Continuous (fun t=>g t b):=by dsimp [g];fun_prop
    simpa [g] using cont.continuousAt.tendsto (x:=0)
  obtain ⟨t,positive,near⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and (l.mono_left nhdsWithin_le_nhds |>.eventually (ball_mem_nhds _ ep))).exists
  let U:=Q∩(g t) ⁻¹' ball u ε
  have op:IsOpen U:=qo.inter (isOpen_ball.preimage (by dsimp [g];fun_prop (disch:=exact f.continuous_of_finiteDimensional)))
  have eq:(fun x:E=>N (g t x)) = (fun y:Space d=>N (u+t • r)+ y) ∘ (fun y:Space d=>(t*s) • y) ∘ L:=by
    funext x;simp [g,map_add,map_smul,L]
  have on:IsOpen ((fun x=>N (g t x)) '' U):=by
    rw [eq];exact ((isOpenMap_add_left _).comp ((isOpenMap_smul₀ (mul_pos positive sp).ne').comp lo)) _ op
  apply ((show U.Nonempty from ⟨b,bq,near⟩).image (fun x=>N (g t x))).mono
  apply interior_maximal _ on
  rintro _ ⟨x,⟨xq,xb⟩,rfl⟩
  refine ⟨g t x,⟨?_,xb⟩,rfl⟩
  simpa only [g,u,smul_add,smul_smul,add_assoc] using incl x xq A t ap positive.le
end EAC.ResultI.Phase15
end

