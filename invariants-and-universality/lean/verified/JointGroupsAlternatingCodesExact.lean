module
public import JointGroupsAlternatingBlocksExact
public import JointGroupsBoundedTensorShapeExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev AbCode (b : Cardinal.{u}) := AbBoundedCode b 0

structure MultiTensorCode (r : ℕ) (b : Cardinal.{u}) where
  axis : Fin r → AbCode b
  result : AbCode b
  tensor :
    letI : ∀ i, AddCommGroup (axis i).verts := fun i => (axis i).agroup
    letI := result.agroup
    MultilinearMap ℤ (fun i => (axis i).verts) result.verts

structure AlternatingCode (r : ℕ) (b : Cardinal.{u}) where
  axis : AbCode b
  result : AbCode b
  form :
    letI := axis.agroup
    letI := result.agroup
    axis.verts [⋀^Fin r]→ₗ[ℤ] result.verts

def MultiTensorReceives {r : ℕ} {a b : Cardinal.{u}}
    (A : MultiTensorCode r a) (H : MultiTensorCode r b) : Prop :=
  letI : ∀ i, AddCommGroup (A.axis i).verts := fun i => (A.axis i).agroup
  letI : ∀ i, AddCommGroup (H.axis i).verts := fun i => (H.axis i).agroup
  letI := A.result.agroup
  letI := H.result.agroup
  ∃ (e : ∀ i, (A.axis i).verts →ₗ[ℤ] (H.axis i).verts) (f : A.result.verts →ₗ[ℤ] H.result.verts),
    (∀ i, Function.Injective (e i)) ∧ Function.Injective f ∧
      ∀ x, H.tensor (fun i => e i (x i)) = f (A.tensor x)

def AlternatingReceives {r : ℕ} {a b : Cardinal.{u}}
    (A : AlternatingCode r a) (H : AlternatingCode r b) : Prop :=
  letI := A.axis.agroup
  letI := H.axis.agroup
  letI := A.result.agroup
  letI := H.result.agroup
  ∃ (e : A.axis.verts →ₗ[ℤ] H.axis.verts) (f : A.result.verts →ₗ[ℤ] H.result.verts),
    Function.Injective e ∧ Function.Injective f ∧
      ∀ x, H.form (fun i => e (x i)) = f (A.form x)

abbrev normalAnyAb {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} (h : Cardinal.mk A ≤ b) :=
  normalAb (fun _ => zero_nsmul _) h

abbrev normalAnyAbIso {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} (h : Cardinal.mk A ≤ b) :=
  normalAbIso (fun _ => zero_nsmul _) h

def normLinear {A : Type u} [AddCommGroup A] {b : Cardinal.{u}} (h : Cardinal.mk A ≤ b) :
    letI := (normalAnyAb h).agroup
    A ≃ₗ[ℤ] (normalAnyAb h).verts :=
  letI := (normalAnyAb h).agroup
  (normalAnyAbIso h).toIntLinearEquiv

def normalMultiTensor {r : ℕ} {A : Fin r → Type u} {D : Type u}
    [∀ i, AddCommGroup (A i)] [AddCommGroup D] {b : Cardinal.{u}}
    (a : ∀ i, Cardinal.mk (A i) ≤ b) (d : Cardinal.mk D ≤ b) (t : MultilinearMap ℤ A D) :
    MultiTensorCode r b :=
  letI : ∀ i, AddCommGroup (normalAnyAb (a i)).verts := fun i => (normalAnyAb (a i)).agroup
  letI := (normalAnyAb d).agroup
  ⟨fun i => normalAnyAb (a i),normalAnyAb d,
    (normLinear d).toLinearMap.compMultilinearMap
      (t.compLinearMap (fun i => (normLinear (a i)).symm.toLinearMap))⟩

def normalAlternating {r : ℕ} {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    {b : Cardinal.{u}} (a : Cardinal.mk A ≤ b) (d : Cardinal.mk D ≤ b)
    (t : A [⋀^Fin r]→ₗ[ℤ] D) : AlternatingCode r b :=
  letI := (normalAnyAb a).agroup
  letI := (normalAnyAb d).agroup
  ⟨normalAnyAb a,normalAnyAb d,
    (normLinear d).toLinearMap.compAlternatingMap (t.compLinearMap (normLinear a).symm.toLinearMap)⟩

def MultiTensorCover (r : ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (MultiTensorReceives (r:=r) (a:=a) (b:=b)) q

def AlternatingCover (r : ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (AlternatingReceives (r:=r) (a:=a) (b:=b)) q

end
end IU.Root.Ch17.JointGroups
