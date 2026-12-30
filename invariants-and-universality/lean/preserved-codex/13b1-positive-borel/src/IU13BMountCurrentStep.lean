import IU13BMountCurrentMeet
import IU13BNativeGStarCodedIIMove
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

/-- Actual successor of the word at the earlier pointer. The assignment
there is retained, including its last ordinal. No parity test or mark
from a longer word occurs in the new node. -/
theorem Every.successor {old xs branch : M.obj}
    (live : Every M Γ S p f) (pm : M.Map p M.omega M.two)
    (bm : M.Map branch M.omega M.omega)
    (iw : M.mem i M.omega) (om : M.Map old i M.omega) (ob : M.sub old branch)
    (xm : M.Map xs n M.two) (xp : M.sub xs p) (fits : M.sub (M.succ i) n)
    (tr : M.isTrans U) (su : M.mem S U) (bu : M.mem β U)
    (gm : M.Map g M.omega H) (prior : NativeRule6Tuple M S f i β g) :
    let k := M.succ i
    ∃ s t u h,
      M.Map s k M.two ∧ M.sub s xs ∧ M.sub s p ∧ M.Map t k M.omega ∧ M.sub t branch ∧
      CodedGStarPred M M.omega k i t old ∧
      M.Map u k Γ ∧ M.sub u f ∧ M.mem u U ∧
      (∀ j, M.mem j k → M.mem (M.ordered j (M.app u j)) U) ∧
      M.Map h M.omega U ∧ NativeRule6Tuple M S u i β g ∧ NativeRule6Tuple M S u k β h ∧
      NodeAt M k s t h ∧ M.mem (M.ordered (M.ordered s t) u) S ∧
      (∀ j, M.mem j k → M.app g j = M.app h j) ∧
      M.app h k = M.ordered i (M.app f i) ∧ M.app g k = M.app h (M.succ k) := by
  intro k
  have kw := M.laws.infinity.1.2 _ iw
  obtain ⟨s,sm,sp⟩ := actual_typed_raw_prefix pm kw
  obtain ⟨t,tm,tb⟩ := actual_typed_raw_prefix bm kw
  have ot := nested_typed_raw_prefix bm om tm ob tb (fun _ h => below_top h)
  obtain ⟨u,h,um,uf,uu,pairs,hm,new,node,_⟩ := live.assign tr su bu kw sm sp tm
  have oldTu : NativeRule6Tuple M S u i β g :=
    ⟨prior.1,fun _ _ hi e => prior.2.1 _ _ hi (uf _ e),prior.2.2⟩
  obtain ⟨same,head,last⟩ := native_rule6_tuple_alignment iw um gm hm oldTu new
  refine ⟨s,t,u,h,sm,nested_typed_raw_prefix pm sm xm sp xp fits,sp,tm,tb,
    ⟨iw,rfl,om,fun _ _ _ ia => ot _ ia⟩,um,uf,uu,pairs,hm,oldTu,new,node,
    live.2 _ _ _ _ kw sm sp tm um uf,same,?_,last⟩
  rw [map_at live.1 (uf _ (um.2 _ (at_top _ _)).2)]
  exact head
end Current
end Arena
end IU13B1.Neeman
