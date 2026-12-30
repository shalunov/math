import IU13BMountOnMove
import IU13BMountDeriveDecoder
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

/-- All three finite tables and the actual arity book of this token
give decoding on the same strength support as its nominal short edge. -/
theorem original_issuer
    (wd : Woodin M δ) (v : levels M δ W) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (td : M.mem τ δ) (it : Inaccessible M τ)
    (ev : Evidence M b book δ W θ Tower Sats Codes Free Largest Inside Inacc Stretch Payload
      Marks Raw Names F PP Par Var EncName namedδ rankX hist β h l k t s mark τ u) :
    M.atPair book.A hist (IU13B1.NativeGstar.IITriple M l t u) ∧ M.atPair b.domain u τ ∧
      M.mem u b.elastic ∧ ∃ a Lq Lower Signed,
      NativePaddedDcpPrefix M (M.app Tower β) M.omega M.empty (M.succ k) h a ∧
      (∀ i, M.mem i (M.succ k) → M.app a i = M.app h i) ∧
      M.mem (M.app Lower τ) (M.app W δ) ∧ StrongBelow M δ Signed τ ∧
      ∀ i, M.mem i δ → ∃ α K, M.mem i α ∧ M.mem α δ ∧ M.mem τ α ∧ Inaccessible M α ∧
        Rule5.DerivedLowerAt M (M.app Tower (M.succ β)) δ W θ τ i α Signed Lq Lower K ∧
        ScopedCanonicalPackedStrengthNames M (M.app Tower (M.succ β)) (M.app Tower β) M.omega
          Par Var β i a τ α K (M.power PP) (Rule5.Frame.child M) (Rule5.Frame.masks M)
            EncName namedδ δ ∧
        ∃ R Y j E F H l₀ r₀,
          Derived.Selected M (M.app Tower (M.succ β)) δ W θ τ α Signed Lq Lower K R Y j E F H ∧
          SourceTables M (M.app W δ) τ α E F H K l₀ r₀ ∧
          ∀ A, M.mem A (M.app W δ) → M.isTrans A → (∃ b, M.mem b A) →
            ∃ T f, Derived.Edge M δ W θ τ α Signed K R Y j A T f := by
  obtain ⟨edge,dom,elastic,m⟩ := selected_token wd v cf dt td it ev
  obtain ⟨a,Lq,Lower,Signed,pref,read,low,st,issue⟩ := m.on_move wd v cf dt td it
  refine ⟨edge,dom,elastic,a,Lq,Lower,Signed,pref,read,low,st,?_⟩
  intro i id
  obtain ⟨α,K,ia,ad,ta,ai,q,p,R,Y,j,E,F,H,sel,edges⟩ := issue i id
  obtain ⟨l₀,r₀,tables⟩ := sel.finite.tables wd.1 v td it ai
  exact ⟨α,K,ia,ad,ta,ai,q,p,R,Y,j,E,F,H,l₀,r₀,sel,tables,edges⟩

end Arena
end IU13B1.Neeman
