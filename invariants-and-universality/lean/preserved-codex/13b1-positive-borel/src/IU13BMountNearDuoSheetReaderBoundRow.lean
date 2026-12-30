import IU13BMountNearDuoSheetReaderKeyEntry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {Q Q' H' b' N row : M.obj}
def BoundRow (M : ZFCModel.{0}) (Q Q' W H H' τ η k row : M.obj) :=
  ∃ ρ B l t E F S D T R G,
    row = (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered k G) T) D) S) F) E) t) l) B) ρ) ∧
    M.mem τ η ∧ M.mem η ρ ∧ M.sub ρ (M.app k τ) ∧
    M.mem B Q ∧ M.mem B Q' ∧ M.sub τ B ∧ M.isTrans B ∧
    M.atPair H τ B ∧ M.atPair H' τ B ∧
    AgreeOn M Q' Q τ B ∧ SourceTables M Q' τ ρ E F S D l t ∧
    Plane M Q τ ρ E F S T R W G ∧ Constants M Q τ G M.omega W k


theorem Entry.genuine
    (cutX : RegularCut M X b H Q) (cutP : RegularCut M P b' H' Q')
    (db : M.mem δ b) (db' : M.mem δ b')
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P f)
    (room : StageRoom M δ θ μ V P) (old : StageRoom M δ θ μ V X)
    (kp : M.mem (M.app f (M.app W δ)) Q')
    (hit : Entry M δ X P (M.app f (M.app W δ)) N g τ η Q (M.app g Q) row) :
    ∃ k, BoundRow M Q Q' (M.app g Q) H H' τ η k row ∧
      ∀ x, M.mem x Q → M.app k x = M.app g x := by
  obtain ⟨ρ,β,C,B,Y,j,l,t,L,E,F,S,D,T,R',G,k,rfl,tm,mr,m,reg,ek,fk,sk,dk,car,co,same⟩ := hit
  obtain ⟨rel,land⟩ := m.identify stage room old
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,kit,read,tab,_⟩ := land.records
  have cut := m.2.2.2.2.1.2.2.2.2
  have od := a₁.inc.1.1
  have td := od.1 _ m.2.1 _ rel.above
  have tk := cutX.hist.ord.1 _ db _ td
  have w := cutX.hist.ord.1 _ tk _ m.1
  have tk' := cutP.hist.ord.1 _ db' _ td
  have w' := cutP.hist.ord.1 _ tk' _ m.1
  obtain ⟨bq,bq',tr,sb,z,z'⟩ := common_graphs cutX cutP db db' cut old.shelter room.shelter
  obtain ⟨_,_,_,_,_,a,b'⟩ := common_base cut cutX cutP db db'
  have low := cutP.relative_local room.work.loc w'
  have sub := low.trans _ kp
  have orig := Registration.recover kit read tab reg (cutP.hist.trans _ cutP.inner _ (sub _ dk))
  have t₀ := table_below cutP room.work.loc w' tk' (cutP.hist.ord.1 _ db' _ m.2.1) orig
    (sub _ ek) (sub _ fk) (sub _ sk) (sub _ dk)
  have p := t₀.plane car (cutX.relative_local old.work.loc w)
    (cutX.hist.bounds cutX.top cutX.lim) (cutX.ordinals _ tk) low z' (fun _ t => t)
  refine ⟨k,⟨ρ,B,l,t,E,F,S,D,T,R',G,rfl,tm,mr,?_,bq,bq',sb,tr,a,b',z,t₀,p,co⟩,same⟩
  rw [same _ (cutX.ordinals _ tk)]
  exact land.jump

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


