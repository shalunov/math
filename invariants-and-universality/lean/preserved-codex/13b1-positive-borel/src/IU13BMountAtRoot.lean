import IU13BMountSelectedToken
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

def AtRoot (V : ZFCModel.{0}) (b : GStarAtoms V) (book : Book V)
    (δ W θ Tower PP Par Var EncName namedδ Tree νL : V.obj) :=
  let e := V.empty
  let start := V.ordered e e
  V.mem start book.H ∧ V.app book.Length start = e ∧ V.app book.Tape start = e ∧
  ∃ g, V.Map g V.omega (V.app Tower (V.succ νL)) ∧ V.atPair g e Tree ∧ V.atPair g V.one νL ∧
    ∀ ζ, V.mem ζ δ → ∃ τ u, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧ V.mem u b.root ∧
      V.atPair book.A start (IU13B1.NativeGstar.IITriple V e e u) ∧
      V.atPair b.domain u τ ∧ V.mem u b.elastic ∧
      IssuedAt V δ W θ Tower PP Par Var EncName namedδ νL e g τ

theorem from_root (wd : Woodin M δ) (v : levels M δ W)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (pad : M.mem Tree (M.app Tower νL)) (mount : Mounted M b Payload Marks rankX book)
    (branch : Root M b book δ W θ Tower Tree T K Sats νL x y Codes Free Largest Inside Inacc Stretch
      Payload Marks Raw Names F PP Par Var EncName namedδ rankX) :
    AtRoot M b book δ W θ Tower PP Par Var EncName namedδ Tree νL := by
  have e : M.mem (M.ordered M.empty M.empty) book.H :=
    (mount.histories _).mpr ⟨M.empty,M.empty,M.laws.infinity.1.1,Calculus.empty_map M _,rfl⟩
  obtain ⟨l₀,t₀⟩ := ordered_inj (M := M) (mount.decode _ e).2
  obtain ⟨g,m,r,s,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cof⟩ := branch pad _ e
  refine ⟨e,l₀.symm,t₀.symm,g,m,r,s,?_⟩
  intro ζ zd
  obtain ⟨τ,u,zt,td,it,root,ev⟩ := cof ζ zd
  exact ⟨τ,u,zt,td,it,root,selected_token wd v cf dt td it ev⟩

end Arena
end IU13B1.Neeman
