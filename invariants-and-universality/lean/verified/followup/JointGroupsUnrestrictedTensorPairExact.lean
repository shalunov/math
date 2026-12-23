module
public import JointGroupsSortedTensorScopeExact
public import JointGroupsSameSigRingCodesExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def dependentPair {X : Fin 2 → Type u} (x : X 0) (y : X 1) (k : Fin 2) : X k :=
  if h : (0 : Fin 2) = k then h ▸ x
  else ((finTwoCases k).resolve_left (Ne.symm h)).symm ▸ y

theorem dependentPair_zero {X : Fin 2 → Type u} (x : X 0) (y : X 1) :
    dependentPair x y 0 = x := by simp [dependentPair]

theorem dependentPair_one {X : Fin 2 → Type u} (x : X 0) (y : X 1) :
    dependentPair x y 1 = y := by simp [dependentPair]

theorem dependentPair_ext {X : Fin 2 → Type u} {v w : ∀ k, X k} (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    v = w := funext fun i => (finTwoCases i).elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)

theorem dependentPair_eta {X : Fin 2 → Type u} (v : ∀ k, X k) :
    dependentPair (v 0) (v 1) = v :=
  dependentPair_ext (dependentPair_zero _ _) (dependentPair_one _ _)

theorem dependentPair_update0 {X : Fin 2 → Type u} [DecidableEq (Fin 2)] (v : ∀ k, X k) (x : X 0) :
    Function.update v 0 x = dependentPair x (v 1) := by
  apply dependentPair_ext <;> simp [dependentPair_zero,dependentPair_one]

theorem dependentPair_update1 {X : Fin 2 → Type u} [DecidableEq (Fin 2)] (v : ∀ k, X k) (y : X 1) :
    Function.update v 1 y = dependentPair (v 0) y := by
  apply dependentPair_ext <;> simp [dependentPair_zero,dependentPair_one]

abbrev rectTensorAxes {b : Cardinal.{u}} (A : BoundedTensorCode b 0) : Fin 2 → AbCode b :=
  fun i => match i.val with | 0 => A.left | _+1 => A.right

abbrev BoundedTensorCode.toMultiTensor {b : Cardinal.{u}} (A : BoundedTensorCode b 0) : MultiTensorCode 2 b := by
  letI : ∀ i, AddCommGroup (rectTensorAxes A i).verts := fun i => (rectTensorAxes A i).agroup
  letI := A.color.agroup
  letI := A.left.agroup
  letI := A.right.agroup
  refine ⟨rectTensorAxes A,A.color,⟨fun v => A.form (v 0) (v 1),?_ ,?_⟩⟩
  · intro _ v i x y
    obtain rfl | rfl := finTwoCases i
    · simp only [dependentPair_update0,dependentPair_zero,dependentPair_one]
      change A.form (x+y) (v 1) = A.form x (v 1) + A.form y (v 1)
      exact congrArg (fun f : A.right.verts →+ A.color.verts => f (v 1)) (map_add A.form x y)
    · simp only [dependentPair_update1,dependentPair_zero,dependentPair_one]
      change A.form (v 0) (x+y) = A.form (v 0) x + A.form (v 0) y
      exact (A.form (v 0)).map_add x y
  · intro _ v i z x
    obtain rfl | rfl := finTwoCases i
    · simp only [dependentPair_update0,dependentPair_zero,dependentPair_one]
      change A.form (z • x) (v 1) = z • A.form x (v 1)
      exact congrArg (fun f : A.right.verts →+ A.color.verts => f (v 1)) (A.form.map_zsmul z x)
    · simp only [dependentPair_update1,dependentPair_zero,dependentPair_one]
      change A.form (v 0) (z • x) = z • A.form (v 0) x
      exact (A.form (v 0)).map_zsmul z x

abbrev MultiTensorCode.toIntegralRect {b : Cardinal.{u}} (A : MultiTensorCode 2 b) : BoundedTensorCode b 0 := by
  letI : ∀ i, AddCommGroup (A.axis i).verts := fun i => (A.axis i).agroup
  letI := A.result.agroup
  refine ⟨A.axis 0,A.axis 1,A.result,AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => A.tensor (dependentPair x y)) ?_) ?_⟩
  · intro y z
    have h := A.tensor.map_update_add (dependentPair x (0 : (A.axis 1).verts)) 1 y z
    simpa only [dependentPair_update1,dependentPair_zero] using h
  · intro x y
    ext1 z
    have h := A.tensor.map_update_add (dependentPair (0 : (A.axis 0).verts) z) 0 x y
    simpa only [AddMonoidHom.mk'_apply,AddMonoidHom.add_apply,dependentPair_update0,dependentPair_one] using h

theorem integralRect_receives_of_multi {a b : Cardinal.{u}} (A : BoundedTensorCode a 0) (H : MultiTensorCode 2 b)
    (h : MultiTensorReceives A.toMultiTensor H) :
    BoundedTensorReceives A H.toIntegralRect := by
  let : ∀ i, AddCommGroup (A.toMultiTensor.axis i).verts := fun i => (A.toMultiTensor.axis i).agroup
  let : AddCommGroup A.color.verts := A.color.agroup
  let : ∀ i, AddCommGroup (H.axis i).verts := fun i => (H.axis i).agroup
  let : AddCommGroup H.result.verts := H.result.agroup
  obtain ⟨e,f,hE,hF,hM⟩ := h
  refine ⟨(e 0).toAddMonoidHom,(e 1).toAddMonoidHom,f.toAddMonoidHom,hE 0,hE 1,hF,fun x y => ?_⟩
  have hh := hM (dependentPair (X:=fun i => (A.toMultiTensor.axis i).verts) x y)
  change H.tensor (fun i => e i (dependentPair (X:=fun i => (A.toMultiTensor.axis i).verts) x y i)) = f (A.form (dependentPair (X:=fun i => (A.toMultiTensor.axis i).verts) x y 0) (dependentPair (X:=fun i => (A.toMultiTensor.axis i).verts) x y 1)) at hh
  change H.tensor (dependentPair (e 0 x) (e 1 y)) = f (A.form x y)
  have hx : (fun i => e i (dependentPair (X:=fun i => (A.toMultiTensor.axis i).verts) x y i)) = dependentPair (e 0 x) (e 1 y) := by
    apply dependentPair_ext <;> simp only [dependentPair_zero,dependentPair_one]
  simpa only [hx,dependentPair_zero,dependentPair_one] using hh

theorem multi_receives_of_integralRect {a b : Cardinal.{u}} (A : MultiTensorCode 2 a) (H : BoundedTensorCode b 0)
    (h : BoundedTensorReceives A.toIntegralRect H) :
    MultiTensorReceives A H.toMultiTensor := by
  let : ∀ i, AddCommGroup (A.axis i).verts := fun i => (A.axis i).agroup
  let : ∀ i, AddCommGroup (H.toMultiTensor.axis i).verts := fun i => (H.toMultiTensor.axis i).agroup
  let : AddCommGroup A.result.verts := A.result.agroup
  let : AddCommGroup H.color.verts := H.color.agroup
  let : AddCommGroup H.left.verts := H.left.agroup
  let : AddCommGroup H.right.verts := H.right.agroup
  obtain ⟨l,r,z,hl,hr,hz,hm⟩ := h
  let e (i : Fin 2) : (A.axis i).verts →ₗ[ℤ] (H.toMultiTensor.axis i).verts :=
    dependentPair (X:=fun i => (A.axis i).verts →ₗ[ℤ] (H.toMultiTensor.axis i).verts)
      l.toIntLinearMap r.toIntLinearMap i
  have hE (i : Fin 2) : Function.Injective (e i) := by
    obtain rfl | rfl := finTwoCases i
    · rw [show e 0 = l.toIntLinearMap from dependentPair_zero _ _]
      exact hl
    · rw [show e 1 = r.toIntLinearMap from dependentPair_one _ _]
      exact hr
  refine ⟨e,z.toIntLinearMap,hE,hz,fun v => ?_⟩
  change H.form (e 0 (v 0)) (e 1 (v 1)) = z (A.tensor v)
  have hh := hm (v 0) (v 1)
  change H.form (l (v 0)) (r (v 1)) = z (A.tensor (dependentPair (v 0) (v 1))) at hh
  rw [show e 0 = l.toIntLinearMap from dependentPair_zero _ _,
    show e 1 = r.toIntLinearMap from dependentPair_one _ _]
  rw [dependentPair_eta] at hh
  exact hh

theorem multiTensorTwo_cover_iff_rect {a b q : Cardinal.{u}} :
    MultiTensorCover 2 a b q ↔ BoundedTensorCover 0 a b q :=
  ⟨cofinalAt_of_coding BoundedTensorCode.toMultiTensor MultiTensorCode.toIntegralRect integralRect_receives_of_multi q,
    cofinalAt_of_coding MultiTensorCode.toIntegralRect BoundedTensorCode.toMultiTensor multi_receives_of_integralRect q⟩

#print axioms multiTensorTwo_cover_iff_rect
end
end IU.Root.Ch17.JointGroups
