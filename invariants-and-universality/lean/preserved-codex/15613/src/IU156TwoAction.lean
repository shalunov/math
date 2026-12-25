module
public import IU156SmallSpecs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-! Corollary 15.6.3, p. 302. Coordinates 1,s,t,st in the additive
group of F₂[s,t]/(s²,t²) and the two commuting units 1+s,1+t. -/
@[expose] public section
open scoped Cardinal
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small.Two

abbrev K := ZMod 2
abbrev M := ULift.{u} (K × K × K × K)
abbrev V := ULift.{u} (K × K)

theorem elemM (x : M.{u}) : x + x = 0 := by
  apply ULift.ext
  ext <;> simp [CharTwo.add_self_eq_zero]

theorem elemV (x : V.{u}) : x + x = 0 := by
  apply ULift.ext
  ext <;> simp [CharTwo.add_self_eq_zero]

/-- Multiply by (1 + a s)(1 + b t). -/
def act (v : V.{u}) (m : M.{u}) : M.{u} :=
  let (a,b) := v.down
  let (x,y,z,w) := m.down
  ⟨x, y + a*x, z + b*x, w + b*y + a*z + a*b*x⟩

theorem act_zero (x : M.{u}) : act 0 x = x := by
  apply ULift.ext
  simp [act]

theorem act_comp (u v : V.{u}) (x : M.{u}) : act (u + v) x = act u (act v x) := by
  apply ULift.ext
  ext <;> simp [act] <;> ring

theorem act_add (u : V.{u}) (x y : M.{u}) : act u (x + y) = act u x + act u y := by
  apply ULift.ext
  ext <;> simp [act] <;> ring

theorem act_smul (u : V.{u}) (r : K) (x : M.{u}) : act u (r • x) = r • act u x := by
  apply ULift.ext
  ext <;> simp [act, smul_eq_mul] <;> ring

theorem act_twice (v : V.{u}) (x : M.{u}) : act v (act v x) = x := by
  rw [← act_comp, elemV, act_zero]

def φ : Multiplicative V.{u} →* MulAut (Multiplicative M.{u}) where
  toFun v :=
    { toFun := fun m => ofAdd (act v.toAdd m.toAdd)
      invFun := fun m => ofAdd (act v.toAdd m.toAdd)
      left_inv := fun m => congrArg ofAdd (act_twice v.toAdd m.toAdd)
      right_inv := fun m => congrArg ofAdd (act_twice v.toAdd m.toAdd)
      map_mul' := fun m n => congrArg ofAdd (act_add v.toAdd m.toAdd n.toAdd) }
  map_one' := MulEquiv.ext fun m => congrArg ofAdd (act_zero m.toAdd)
  map_mul' := fun v w => MulEquiv.ext fun m => congrArg ofAdd (act_comp v.toAdd w.toAdd m.toAdd)

theorem hlin (v : V.{u}) (r : K) (m : M.{u}) :
    (φ (ofAdd v) (ofAdd (r • m))).toAdd = r • (φ (ofAdd v) (ofAdd m)).toAdd :=
  act_smul v r m

abbrev Seed := SemidirectProduct (Multiplicative M.{u}) (Multiplicative V.{u}) φ

theorem cardM : Cardinal.mk M.{u} = 16 := by
  rw [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, ZMod.card]
  norm_num

theorem cardV : Cardinal.mk V.{u} = 4 := by
  rw [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_prod, ZMod.card]
  norm_num

theorem card : Cardinal.mk Seed.{u} = 64 := by
  rw [Cardinal.mk_congr SemidirectProduct.equivProd, ← Cardinal.mul_def,
    Cardinal.mk_congr (Multiplicative.toAdd : Multiplicative M.{u} ≃ M.{u}),
    Cardinal.mk_congr (Multiplicative.toAdd : Multiplicative V.{u} ≃ V.{u}), cardM, cardV]
  norm_num

#print axioms hlin
#print axioms card
end IU.Root.Ch17.JointGroups.Boundary.Small.Two
