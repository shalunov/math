module
public import JointGroupsSameSigDisplayExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure NonunitalRingCode (a : Cardinal.{u}) where
  verts : Set a.ord.ToType
  ring : NonUnitalNonAssocRing verts

section RingLinear
variable {X : Type u} [NonUnitalNonAssocRing X]

def ringLeftAdd (y : X) : X →+ X where
  toFun x := x * y
  map_zero' := zero_mul y
  map_add' x z := add_mul x z y

def ringRightAdd (x : X) : X →+ X where
  toFun y := x * y
  map_zero' := mul_zero x
  map_add' y z := mul_add x y z

theorem finTwoCases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

def integerMulMultilinear : MultilinearMap ℤ (fun _ : Fin 2 => X) X where
  toFun x := x 0 * x 1
  map_update_add' m i x y := by
    obtain rfl | rfl := finTwoCases i
    · simp [add_mul]
    · simp [mul_add]
  map_update_smul' m i c x := by
    obtain rfl | rfl := finTwoCases i
    · have hh := (ringLeftAdd (m 1)).map_zsmul c x
      change (c • x) * m 1 = c • (x * m 1) at hh
      simpa using hh
    · have hh := (ringRightAdd (m 0)).map_zsmul c x
      change m 0 * (c • x) = c • (m 0 * x) at hh
      simpa using hh
end RingLinear

section Decode
variable {X : Type u} [AddCommGroup X]
variable (m : MultilinearMap ℤ (fun _ : Fin 2 => X) X)

def mulFromMultilinear (x y : X) : X :=
  m (fun k => if k = 0 then x else y)

omit [AddCommGroup X] in
theorem twoFn_ext {v w : Fin 2 → X} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w :=
  funext fun i => (finTwoCases i).elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)

theorem mulFromMultilinear_apply (v : Fin 2 → X) : mulFromMultilinear m (v 0) (v 1) = m v := by
  apply congrArg m
  exact twoFn_ext (by simp) (by simp)

omit [AddCommGroup X] in
theorem mulFromMultilinear_updateZero (x y : X) :
    Function.update (fun _ : Fin 2 => y) 0 x = (fun k => if k = 0 then x else y) := by
  apply twoFn_ext <;> simp

omit [AddCommGroup X] in
theorem mulFromMultilinear_updateOne (x y : X) :
    Function.update (fun _ : Fin 2 => x) 1 y = (fun k => if k = 0 then x else y) := by
  apply twoFn_ext <;> simp

theorem mulFromMultilinear_left (x y z : X) :
    mulFromMultilinear m x (y+z) = mulFromMultilinear m x y + mulFromMultilinear m x z := by
  simpa only [mulFromMultilinear_updateOne,mulFromMultilinear] using m.map_update_add (fun _ => x) 1 y z

theorem mulFromMultilinear_right (x y z : X) :
    mulFromMultilinear m (x+y) z = mulFromMultilinear m x z + mulFromMultilinear m y z := by
  simpa only [mulFromMultilinear_updateZero,mulFromMultilinear] using m.map_update_add (fun _ => z) 0 x y

abbrev ringFromMultilinear : NonUnitalNonAssocRing X where
  toAddCommGroup := inferInstance
  mul := mulFromMultilinear m
  zero_mul x := m.map_coord_zero 0 (by simp)
  mul_zero x := m.map_coord_zero 1 (by simp)
  left_distrib := mulFromMultilinear_left m
  right_distrib := mulFromMultilinear_right m
end Decode

abbrev NonunitalRingCode.sorted {a : Cardinal.{u}} (A : NonunitalRingCode a) :
    SortedAddCode (oneSortedBinarySignature.{u}) a :=
  letI := A.ring
  ⟨fun _ => ⟨A.verts,A.ring.toAddCommGroup,fun x => zero_nsmul x⟩,fun _ => integerMulMultilinear⟩

abbrev SortedAddCode.toNonunitalRing {a : Cardinal.{u}}
    (A : SortedAddCode (oneSortedBinarySignature.{u}) a) : NonunitalRingCode a :=
  letI := (A.carrier PUnit.unit).agroup
  ⟨(A.carrier PUnit.unit).verts,ringFromMultilinear (A.operate PUnit.unit)⟩

def NonunitalRingReceives (pure : Bool) {a b : Cardinal.{u}} (A : NonunitalRingCode a) (H : NonunitalRingCode b) :
    Prop :=
  letI := A.ring
  letI := H.ring
  ∃ e : A.verts →+ H.verts,
    (if pure then PureAddEmbedding e else Function.Injective e) ∧ ∀ x y, e (x * y) = (e x) * (e y)

def NonunitalRingCover (pure : Bool) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (NonunitalRingReceives pure (a:=a) (b:=b)) q

def NonunitalRingNumber (pure : Bool) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | NonunitalRingCover pure a b q}

end
end IU.Root.Ch17.JointGroups
