module
public import StrictFixedReducedPatch16
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows FlatSlice16
variable {d n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}

theorem coordinate_minor {J:Type} (a:J→WeightCone d→ₗ[ℝ]ℝ)
    (sep:∀v,(∀j,a j v=0)→v=0):
    ∃e:Fin d ↪ J,Function.Bijective (fun v:WeightCone d=>fun i:Fin d=>a (e i) v):=by
  classical
  obtain ⟨T,sub,card,sp,_⟩:=Submodule.exists_finset_span_eq_linearIndepOn ℝ (range a)
  choose j ij using (fun q:↥T=>sub q.property)
  let f:WeightCone d→ₗ[ℝ](↥T→ℝ):=LinearMap.pi (fun q=>q.val)
  have inj:Function.Injective f:=by
    intro x y e
    apply sub_eq_zero.mp
    apply sep
    intro k
    have m:a k∈Submodule.span ℝ (T:Set (WeightCone d→ₗ[ℝ]ℝ)):=sp ▸ Submodule.subset_span (mem_range_self k)
    have all (b:WeightCone d→ₗ[ℝ]ℝ) (hb:b∈Submodule.span ℝ (T:Set (WeightCone d→ₗ[ℝ]ℝ))):b (x-y)=0:=by
      induction hb using Submodule.span_induction with
      | mem g hg=>rw [map_sub,sub_eq_zero];exact congrFun e ⟨g,hg⟩
      | zero=>simp
      | add p q _ _ pp qq=>simp [pp,qq]
      | smul c q _ h=>simp [h]
    exact all _ m
  have lb:=LinearMap.finrank_le_finrank_of_injective inj
  have ub:finrank ℝ (Submodule.span ℝ (range a))≤finrank ℝ (Module.Dual ℝ (WeightCone d)):=Submodule.finrank_le _
  rw [Subspace.dual_finrank_eq] at ub
  have eq:Fintype.card ↥T=d:=by simpa using le_antisymm (by simpa [card] using ub) (by simpa using lb)
  let e:Fin d≃↥T:=(Fintype.equivFinOfCardEq eq).symm
  have mono:Function.Injective j:=by intro q q' h;apply Subtype.ext;rw [←ij q,←ij q',h]
  let b:Fin d ↪ J:=e.toEmbedding.trans ⟨j,mono⟩
  let g:WeightCone d→ₗ[ℝ]WeightCone d:=LinearMap.pi (fun i=>a (b i))
  have gi:Function.Injective g:=by
    intro x y eq;apply inj;funext q
    have h:=congrFun eq (e.symm q)
    change a (j (e (e.symm q))) x=a (j (e (e.symm q))) y at h
    rwa [e.apply_symm_apply,ij] at h
  exact ⟨b,gi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp gi⟩
end EAC.ResultI.StrictCone.OrdLift16
end
