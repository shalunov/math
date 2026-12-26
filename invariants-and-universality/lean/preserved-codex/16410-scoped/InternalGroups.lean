import CohenModel

/-! Internal group objects in the common ZFC model language. -/
set_option autoImplicit false
set_option warningAsError true

universe u
namespace IU16410

namespace Sets
variable (M : Sets.{u})
def Product (X Y Z : M.obj) := ∀ z, M.mem z Z ↔
  ∃ x y, M.mem x X ∧ M.mem y Y ∧ z = M.ordered x y
def productAt (m x y : M.obj) := M.app m (M.ordered x y)
end Sets

structure GroupCode (M : ZFCModel.{u}) where
  carrier : M.obj
  mul : M.obj
  id : M.obj
  inv : M.obj
  unit_mem : M.mem id carrier
  binary : ∃ d, M.Product carrier carrier d ∧ M.Map mul d carrier
  unary : M.Map inv carrier carrier
  assoc : ∀ x y z, M.mem x carrier → M.mem y carrier → M.mem z carrier →
    M.productAt mul (M.productAt mul x y) z = M.productAt mul x (M.productAt mul y z)
  unit_law : ∀ x, M.mem x carrier →
    M.productAt mul id x = x ∧ M.productAt mul x id = x
  inv_law : ∀ x, M.mem x carrier →
    M.productAt mul (M.app inv x) x = id ∧ M.productAt mul x (M.app inv x) = id

variable {M : ZFCModel.{u}}
def GroupCode.prod (G : GroupCode M) := M.productAt G.mul
def GroupCode.inverse (G : GroupCode M) := M.app G.inv

def Hom (G H : GroupCode M) (f : M.obj) : Prop :=
  M.Map f G.carrier H.carrier ∧ M.app f G.id = H.id ∧
  ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    M.app f (G.prod x y) = H.prod (M.app f x) (M.app f y)

def Embedding (G H : GroupCode M) (f : M.obj) := Hom G H f ∧ M.InjOn f G.carrier
def UniversalAbstract (N : ZFCModel.{u}) (k : N.obj) : Prop :=
  ∃ H : GroupCode N, N.Equinum H.carrier k ∧
    ∀ G : GroupCode N, N.AtMost G.carrier k → ∃ f, Embedding G H f

end IU16410
