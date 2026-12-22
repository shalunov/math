module
public import ECCountPhysicalReach16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Freeze15 Tropical
variable {n a k:ℕ} {B:Set (Vec a)}
def canonicalVisible (Γ:Set (Space n)) (N:Space n→ₗ[ℝ]Space n) (K:Submodule ℝ (Space n)) (nk:∀x,N x∈K):Set (Space n):=
  let b:K≃L[ℝ]Space (finrank ℝ K):=(Module.finBasis ℝ K).equivFun.toContinuousLinearEquiv
  visibleLocus Γ (b.toContinuousLinearMap.comp (N.codRestrict K nk).toContinuousLinearMap)
theorem physical_reach_visible {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D:ChowData B n) (inj:Function.Injective D.w) (h:CoordRing B) (Y:Set (Vec (a+n)))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω h≠0→D.valid Y ω) (τ:Vec (k+1)→CoordRing B→ₐ[ℂ]ℂ) (v:Space k)
    (o:Fin D.m→ℤ) (u:Fin D.m→Vec (k+1)→ℂ) (repr:CoefficientsOn τ D.A D.Q h (Freeze15.center v) o u)
    (live:∃j,D.A j≠0) (N:Space n→ₗ[ℝ]Space n) (K:Submodule ℝ (Space n)) (nk:∀x,N x∈K)
    (eq:n=finrank ℝ K+2) (dim:D.d≤finrank ℝ K)
    (r:Space n) (f:E→ₗ[ℝ]Space n) (O:Set E) (e:E≃ₗ[ℝ]K) (agree:∀x,(e x).val=N (f x)):
    let Γ:=valuedSupport D.w (fun i=>if D.A i=0 then 0 else u i (Freeze15.center v)) (fun i=>(o i:ℝ))
    ValuedSeed Γ r f O → (IsClosed Γ ∧ canonicalVisible Γ N K nk⊆Γ ∧ PhysicalReach (canonicalVisible Γ N K nk) r N K):=by
  intro Γ seed
  let b:K≃L[ℝ]Space (finrank ℝ K):=(Module.finBasis ℝ K).equivFun.toContinuousLinearEquiv
  let F:=N.codRestrict K nk
  let A:=b.toContinuousLinearMap.comp F.toContinuousLinearMap
  have onto:Function.Surjective (A.toLinearMap.comp f):=by
    intro y;refine ⟨e.symm (b.symm y),?_⟩
    change b (F (f _))=y;apply Eq.trans _ (b.apply_symm_apply y);apply congrArg b
    apply Subtype.ext
    exact (agree _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  obtain ⟨cl,C,cp,move⟩:=concrete_chow_control D inj h Y valid τ v o u repr live eq dim A
  let R:=visibleLocus Γ A
  refine ⟨cl,visible_subset cl _,R,visible_closed _ _,Subset.rfl,seed.visible A onto,C*max 1 ‖b.toContinuousLinearMap‖,mul_pos cp (lt_of_lt_of_le zero_lt_one (le_max_left ..)),?_⟩
  intro x xr v
  obtain ⟨y,yr,shift,bd⟩:=move x xr (b v)
  have m:F (y-x)=v:=b.injective shift
  have ub:‖b v‖≤max 1 ‖b.toContinuousLinearMap‖*‖v‖:=(b.toContinuousLinearMap.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  exact ⟨y,yr,congrArg Subtype.val m,(bd.trans (mul_le_mul_of_nonneg_left ub cp.le)).trans_eq (mul_assoc ..).symm⟩
end EAC.ResultI.Phase15
end

