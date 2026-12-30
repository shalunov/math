import IU13BMountDeriveSameTower
import IU13BNativeRule5MountRoot
import IU13BMountCommonRank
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
open IU13B1.RankClock IU13B1.NativeGstar.Rule5Mount
variable {b : GStarAtoms M} {book : Book M}
variable {Clock K Tree θ Tower νL Pool Par Subtype High Cap : M.obj}
variable {Sats Codes Free Largest Inside Inacc Stretch Payload Marks Raw Names
  PP Var EncName namedδ rankX hist β k s mark τ u ζ : M.obj}

set_option maxRecDepth 16000
set_option maxHeartbeats 50000000

def IssuedAt (V : ZFCModel.{0}) (δ W θ Tower PP Par Var EncName namedδ β k h τ : V.obj) :=
  ∃ a Lq Lower Signed,
    NativePaddedDcpPrefix V (V.app Tower β) V.omega V.empty (V.succ k) h a ∧
    (∀ i, V.mem i (V.succ k) → V.app a i = V.app h i) ∧
    V.mem (V.app Lower τ) (V.app W δ) ∧ StrongBelow V δ Signed τ ∧
    ∀ i, V.mem i δ → ∃ α K, V.mem i α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
      Rule5.DerivedLowerAt V (V.app Tower (V.succ β)) δ W θ τ i α Signed Lq Lower K ∧
      ScopedCanonicalPackedStrengthNames V (V.app Tower (V.succ β)) (V.app Tower β) V.omega
        Par Var β i a τ α K (V.power PP) (Rule5.Frame.child V) (Rule5.Frame.masks V)
          EncName namedδ δ ∧
      ∃ R Y j E F H, Derived.Selected V (V.app Tower (V.succ β)) δ W θ τ α Signed Lq
        Lower K R Y j E F H

theorem selected_token (wd : Woodin M δ) (v : levels M δ W)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (td : M.mem τ δ)
    (it : Inaccessible M τ)
    (ev : Evidence M b book δ W θ Tower Sats Codes Free Largest Inside Inacc Stretch Payload
      Marks Raw Names F PP Par Var EncName namedδ rankX hist β h l k t s mark τ u) :
    M.atPair book.A hist (IU13B1.NativeGstar.IITriple M l t u) ∧
      M.atPair b.domain u τ ∧ M.mem u b.elastic ∧
      IssuedAt M δ W θ Tower PP Par Var EncName namedδ β k h τ := by
  obtain ⟨_,dom,_,_,_,_,_,elastic,_,read,_,a,Lq,Bq,Lower,Signed,pref,r,_,_,low,_,_,_,_,st,moves⟩ := ev
  refine ⟨read,dom,elastic,a,Lq,Lower,Signed,pref,r,low,st,?_⟩
  intro i id
  obtain ⟨α,K,ia,ad,ta,ai,q,p⟩ := moves i id
  refine ⟨α,K,ia,ad,ta,ai,q,p,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,z⟩ := q
  exact Derived.selected_tower wd.1 v cf dt td ad ta it.2.1 z

end Arena
end IU13B1.Neeman
