module
public import StrictOpenMaskSector16
public import StrictPhysicalGenericCenters16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone StrictCone.Freeze15
variable {m n q d k:ℕ}
def clockAt (v:Space d) (j:ℕ):Vec (d+1):=Fin.cons (Real.exp (-(j:ℝ)):ℂ) (imagCenter v)
theorem clock_converges (v:Space d):Tendsto (clockAt v) atTop (𝓝 (Freeze15.center v)):=by
  apply tendsto_pi_nhds.mpr;intro i;refine Fin.cases ?_ (fun k=>?_) i
  · change Tendsto (fun j:ℕ=>(Real.exp (-(j:ℝ)):ℂ)) atTop _
    rw [Freeze15.center,boundaryInclusion_head]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  · simp [clockAt,Freeze15.center]

/-- A transverse open patch at the exact real leading direction, with one
bounded translate. Its two-parameter cone contains every point a*r on its
boundary, not merely nearby perturbed directions. -/
def ValuedSeed {E:Type} [TopologicalSpace E] (Γ:Set (Space n)) (r:Space n) (f:E→Space n) (O:Set E):Prop:=
  ∃z:Space n,∃s:ℝ,0<s∧∃Q:Set E,IsOpen Q∧Q.Nonempty∧Q⊆O∧∀x∈Q,∀a b:ℝ,0≤a→0≤b→
     z+(a • r+b • (r+s • f x))∈Γ

theorem seed_patch {R:Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    {V:HExp q (n+1) m} {A:Fin m→R} (D:GuardedChow V A) (an:A≠0) (σ:R→ₐ[ℂ]ℂ) (ok:σ D.h≠0)
    (τ:Vec (d+1)→R→ₐ[ℂ]ℂ) (v:Space d) (o:D.requests→ℤ) (u:D.requests→Vec (d+1)→ℂ)
    (ou:∀j,D.value j≠0→OrderUnit (fun z=>τ z (D.value j)) (Freeze15.center v) (o j) (u j))
    (guard:∀ᶠ z in 𝓝 (Freeze15.center v),z 0≠0→τ z D.h≠0)
    {E:Type} [TopologicalSpace E] (r:Space n) (f:E→Space n) (fc:Continuous f)
    (O:Set E) (op:IsOpen O) (on:O.Nonempty) (δ:ℝ) (dp:0<δ)
    (patch:∀ x ∈ O, ∀ s : ℝ, 0 ≤ s → s < δ → (r + s • f x) ∈ Trop (toricSupport V (fun i=>σ (A i)))):
    let c:Vec m:=fun i=>if A i=0 then 0 else u (.inl i) (Freeze15.center v)
    ValuedSeed (valuedSupport V c (fun i=>(o (.inl i):ℝ))) r f O:=by
  classical
  let c:Vec m:=fun i=>if A i=0 then 0 else u (.inl i) (Freeze15.center v)
  obtain ⟨s,sp,sd,Q,qo,qn,sub,x,xq,cell⟩:=open_mask_sector V c r f fc O op on δ dp
  have pel:∀ᶠ j:ℕ in atTop,τ (clockAt v j) D.h≠0:=( (clock_converges v).eventually guard).mono (fun j h=>h (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))
  obtain ⟨z,all⟩:=D.seed an σ ok τ (Freeze15.center v) o u ou (clockAt v) (fun j:ℕ=>(j:ℝ)) (clock_converges v)
    tendsto_natCast_atTop_atTop (.of_forall fun _=>rfl) pel _ (patch x (sub xq) s sp.le sd)
  refine ⟨z,s,sp,Q,qo,qn,sub,fun y yq a b ap bp=>all _ (fun i hi=>?_ )⟩
  have cr:low c (costDir V r) i:=(cell i hi).1
  have cy:low c (costDir V (r+s • f y)) i:=(cell i hi).2 y yq
  refine ⟨cr.1,fun j jn=>?_⟩
  simpa only [costDir,←qrow_apply,map_add,map_smul,smul_eq_mul] using add_le_add (mul_le_mul_of_nonneg_left (cr.2 _ jn) ap) (mul_le_mul_of_nonneg_left (cy.2 _ jn) bp)
end EAC.ResultI.Phase15
end

