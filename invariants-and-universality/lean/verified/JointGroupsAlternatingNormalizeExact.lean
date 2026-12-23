module
public import JointGroupsAlternatingCodesExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section TensorHost
variable {r : ℕ} {a b : Cardinal.{u}} (H : MultiTensorCode r b)
local instance normalizationTargetAxisGroup (i : Fin r) : AddCommGroup (H.axis i).verts := (H.axis i).agroup
local instance normalizationTargetResultGroup : AddCommGroup H.result.verts := H.result.agroup

theorem normalMultiTensor_read {X : Fin r → Type u} {Y : Type u}
    [∀ i, AddCommGroup (X i)] [AddCommGroup Y] (s : ∀ i, Cardinal.mk (X i) ≤ a)
    (d : Cardinal.mk Y ≤ a) (t : MultilinearMap ℤ X Y)
    (h : MultiTensorReceives (normalMultiTensor s d t) H) :
    ∃ (e : ∀ i, X i →ₗ[ℤ] (H.axis i).verts) (f : Y →ₗ[ℤ] H.result.verts),
      (∀ i, Function.Injective (e i)) ∧ Function.Injective f ∧
        ∀ x, H.tensor (fun i => e i (x i)) = f (t x) := by
  let : ∀ i, AddCommGroup ((normalMultiTensor s d t).axis i).verts :=
    fun i => ((normalMultiTensor s d t).axis i).agroup
  let : AddCommGroup (normalMultiTensor s d t).result.verts := (normalMultiTensor s d t).result.agroup
  let : ∀ i, AddCommGroup (normalAnyAb (s i)).verts := fun i => (normalAnyAb (s i)).agroup
  let : AddCommGroup (normalAnyAb d).verts := (normalAnyAb d).agroup
  obtain ⟨e,f,he,hf,h⟩ := h
  let e' (i : Fin r) := (e i).comp (normLinear (s i)).toLinearMap
  let f' := f.comp (normLinear d).toLinearMap
  refine ⟨e',f',fun i => (he i).comp (normLinear (s i)).injective,
    hf.comp (normLinear d).injective,fun x => ?_⟩
  have hx := h (fun i => normLinear (s i) (x i))
  change H.tensor (fun i => e' i (x i)) =
    f' (t (fun i => (normLinear (s i)).symm (normLinear (s i) (x i)))) at hx
  simpa only [LinearEquiv.symm_apply_apply] using hx
end TensorHost

section AltHost
variable {r : ℕ} {a b : Cardinal.{u}} (H : AlternatingCode r b)
local instance normalizationAltTargetAxisGroup : AddCommGroup H.axis.verts := H.axis.agroup
local instance normalizationAltTargetResultGroup : AddCommGroup H.result.verts := H.result.agroup

theorem normalAlternating_read {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    (s : Cardinal.mk X ≤ a) (d : Cardinal.mk Y ≤ a) (t : X [⋀^Fin r]→ₗ[ℤ] Y)
    (h : AlternatingReceives (normalAlternating s d t) H) :
    ∃ (e : X →ₗ[ℤ] H.axis.verts) (f : Y →ₗ[ℤ] H.result.verts),
      Function.Injective e ∧ Function.Injective f ∧
        ∀ x, H.form (fun i => e (x i)) = f (t x) := by
  let : AddCommGroup (normalAlternating s d t).axis.verts := (normalAlternating s d t).axis.agroup
  let : AddCommGroup (normalAlternating s d t).result.verts := (normalAlternating s d t).result.agroup
  let : AddCommGroup (normalAnyAb s).verts := (normalAnyAb s).agroup
  let : AddCommGroup (normalAnyAb d).verts := (normalAnyAb d).agroup
  obtain ⟨e,f,he,hf,h⟩ := h
  let e' := e.comp (normLinear s).toLinearMap
  let f' := f.comp (normLinear d).toLinearMap
  refine ⟨e',f',he.comp (normLinear s).injective,hf.comp (normLinear d).injective,fun x => ?_⟩
  have hx := h (fun i => normLinear s (x i))
  change H.form (fun i => e' (x i)) =
    f' (t (fun i => (normLinear s).symm (normLinear s (x i)))) at hx
  simpa only [LinearEquiv.symm_apply_apply] using hx
end AltHost

section IntoAlt
variable {r : ℕ} {a b : Cardinal.{u}} (A : AlternatingCode r a)
local instance normalizationAltSourceAxisGroup : AddCommGroup A.axis.verts := A.axis.agroup
local instance normalizationAltSourceResultGroup : AddCommGroup A.result.verts := A.result.agroup

theorem into_normalAlternating {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    (s : Cardinal.mk X ≤ b) (d : Cardinal.mk Y ≤ b) (t : X [⋀^Fin r]→ₗ[ℤ] Y)
    (e : A.axis.verts →ₗ[ℤ] X) (f : A.result.verts →ₗ[ℤ] Y)
    (he : Function.Injective e) (hf : Function.Injective f)
    (h : ∀ x, t (fun i => e (x i)) = f (A.form x)) :
    AlternatingReceives A (normalAlternating s d t) := by
  let : AddCommGroup (normalAlternating s d t).axis.verts := (normalAlternating s d t).axis.agroup
  let : AddCommGroup (normalAlternating s d t).result.verts := (normalAlternating s d t).result.agroup
  let : AddCommGroup (normalAnyAb s).verts := (normalAnyAb s).agroup
  let : AddCommGroup (normalAnyAb d).verts := (normalAnyAb d).agroup
  let e' := (normLinear s).toLinearMap.comp e
  let f' := (normLinear d).toLinearMap.comp f
  refine ⟨e',f',(normLinear s).injective.comp he,(normLinear d).injective.comp hf,fun x => ?_⟩
  change normLinear d (t (fun i => (normLinear s).symm (normLinear s (e (x i))))) =
      normLinear d (f (A.form x))
  simp only [LinearEquiv.symm_apply_apply,h]
end IntoAlt

#print axioms normalMultiTensor_read
#print axioms normalAlternating_read
#print axioms into_normalAlternating
end
end IU.Root.Ch17.JointGroups
