module
public import JointGroupsAlternatingNormalizeExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def repeatAlternatingAxes {r : ℕ} {b : Cardinal.{u}} (A : AlternatingCode r b) : MultiTensorCode r b :=
  letI := A.axis.agroup
  letI := A.result.agroup
  ⟨fun _ => A.axis,A.result,A.form.toMultilinearMap⟩

section Multi
variable {r : ℕ} {a : Cardinal.{u}} (T : MultiTensorCode r a)
local instance blockTransportMultiAxisGroup (i : Fin r) : AddCommGroup (T.axis i).verts := (T.axis i).agroup
local instance blockTransportMultiResultGroup : AddCommGroup T.result.verts := T.result.agroup

def alternatingBlockHost (ha : ℵ₀ ≤ a) : AlternatingCode r a :=
  normalAlternating (finite_group_product_card ha (fun i => abBounded_size (T.axis i)))
    (abBounded_size T.result) (multilinearBlockAlternation T.tensor)

theorem block_request_decodes {b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (H : AlternatingCode r b)
    (h : AlternatingReceives (alternatingBlockHost T ha) H) :
    MultiTensorReceives T (repeatAlternatingAxes H) := by
  let : AddCommGroup H.axis.verts := H.axis.agroup
  let : AddCommGroup H.result.verts := H.result.agroup
  obtain ⟨e,f,he,hf,hm⟩ := normalAlternating_read H
    (finite_group_product_card ha (fun i => abBounded_size (T.axis i)))
    (abBounded_size T.result) (multilinearBlockAlternation T.tensor) h
  let E (i : Fin r) : (T.axis i).verts →ₗ[ℤ] H.axis.verts :=
    e.comp (LinearMap.single ℤ (fun j => (T.axis j).verts) i)
  have hE (i : Fin r) : Function.Injective (E i) := by
    apply he.comp
    intro x y hxy
    have heq := congrFun hxy i
    simpa only [LinearMap.single_apply,Pi.single_eq_same] using heq
  refine ⟨E,f,hE,hf,fun x => ?_⟩
  change H.form (fun i => e (LinearMap.single ℤ (fun j => (T.axis j).verts) i (x i))) = f (T.tensor x)
  rw [hm, multilinearBlockAlternation_on_axes]
end Multi

section Alt
variable {r : ℕ} {a b : Cardinal.{u}} (A : AlternatingCode r a)
local instance blockTransportAltAxisGroup : AddCommGroup A.axis.verts := A.axis.agroup
local instance blockTransportAltResultGroup : AddCommGroup A.result.verts := A.result.agroup

theorem alternating_request_tensor (hr : 0 < r) (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    ∃ T : MultiTensorCode r a, ∀ H : MultiTensorCode r b, MultiTensorReceives T H →
      AlternatingReceives A (alternatingBlockHost H (ha.trans hab)) := by
  obtain ⟨d,hd⟩ := embeds_small_divisible A.result.verts (abBounded_size A.result)
  let d' := d.toIntLinearMap
  obtain ⟨t,ht⟩ := divisible_alternation_surjective (d'.compAlternatingMap A.form)
  let s (i : Fin r) : Cardinal.mk A.axis.verts ≤ a := abBounded_size A.axis
  let size : Cardinal.mk (SmallDivisible a) ≤ a := (smallDivisible_card ha).le
  refine ⟨normalMultiTensor s size t,fun H h => ?_⟩
  let : ∀ i, AddCommGroup (H.axis i).verts := fun i => (H.axis i).agroup
  let : AddCommGroup H.result.verts := H.result.agroup
  obtain ⟨e,f,he,hf,hm⟩ := normalMultiTensor_read H s size t h
  let E := LinearMap.pi e
  let F := f.comp d'
  have hE : Function.Injective E := by
    intro x y hxy
    exact he ⟨0,hr⟩ (congrFun hxy ⟨0,hr⟩)
  refine into_normalAlternating A (finite_group_product_card (ha.trans hab)
    (fun i => abBounded_size (H.axis i))) (abBounded_size H.result)
    (multilinearBlockAlternation H.tensor) E F hE (hf.comp hd) (fun x => ?_)
  have hmap := multilinearBlockAlternation_map t H.tensor e f hm x
  change multilinearBlockAlternation H.tensor (fun j i => e i (x j)) = f (d' (A.form x))
  rw [hmap,ht]
  rfl
end Alt

theorem alternating_tensor_covers_iff {r : ℕ} (hr : 0 < r) {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (q : Cardinal.{u}) :
    AlternatingCover r a b q ↔ MultiTensorCover r a b q := by
  choose ask hAsk using fun A => alternating_request_tensor (b:=b) A hr ha hab
  exact ⟨cofinalAt_of_coding (fun T => alternatingBlockHost T ha) repeatAlternatingAxes
      (fun T H => block_request_decodes T ha H) q,
    cofinalAt_of_coding ask (fun H => alternatingBlockHost H (ha.trans hab)) hAsk q⟩

/-- Alternating tensors (15.4.4, uni:alttens): at all bounds, with
the same input homomorphism in every coordinate, and actual finite arity. -/
theorem alternating_tensor_universality {r : ℕ} (hr : 2 ≤ r) {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    sInf {q | AlternatingCover r a b q} = sInf {q | MultiTensorCover r a b q} :=
  congrArg sInf (Set.ext fun q => alternating_tensor_covers_iff (by omega) ha hab q)

#print axioms alternating_tensor_covers_iff
#print axioms alternating_tensor_universality
end
end IU.Root.Ch17.JointGroups
