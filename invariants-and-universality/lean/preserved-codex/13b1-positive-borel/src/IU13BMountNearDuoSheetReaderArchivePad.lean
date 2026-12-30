import IU13BMountNearDuoSheetReaderArchiveReply
import IU13BMountNearDuoSheetReaderTrackPad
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
def ArchivePad (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table d u R μ V X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) :=
  r₁.k = M.empty →
  ∃ β C B, PadView M δ X i β C B (M.app f (M.app W δ)) ∧
  ∃ p, AcrossRanks a₁ (M.succ r₁.k) p Witness.query ∧
  ∃ x, Shorter e₁ r₁.k r₁.u i x ∧ Entered e₁ f i r₁.k x ∧
  ∃ H, M.Map H r₁.k (M.app f Γ) ∧ M.sub (M.app f M.empty) H ∧
    M.mem (M.ordered (M.ordered r₁.s r₁.t) H) (M.app f Tree) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) r₁.k H r₁.u (M.app f νL) ∧
    Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Tree) r₁.k H r₁.u (M.app f νH) ∧
    LowerRecord M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Table) (M.app f Tree) r₁.k H (M.app f νH)
      (M.succ (M.app f νH)) x i (M.app e₁.payload x) (M.succ r₁.k) ∧
    ∀ y, M.mem y δ → ∃ ξ v, Returned e₁ f Catalog r₁.k r₁.s r₁.t H i x y ξ v ∧
      MarkedReply e₁ r₁.k v ξ ∧ ArchiveReply p₀ I₀ E₀ Γ Catalog d u R μ V X f h₀ r₁ i β C B x p v ξ

theorem archive_pad (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (linked : Attached e₁) (pref : Preferred p₀ I₀ E₀)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (data : PadData e₁ Γ νH Catalog Table (M.app V μ))
    (old : Tracked p₀ I₀ E₀ d u R μ V X f h₀ r₁ i)
    (past : Archived p₀ Γ Catalog X f h₀ r₁.n i) (nonzero : r₁.n ≠ M.empty)
    (plan : TrackPad p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i) :
    ArchivePad p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i := by
  intro zero
  have now := old.valid
  have room := old.room
  obtain ⟨β,C,B,view,p,full,x,cut,xe,H,vm,sub,node,lo,hi,record,go⟩ := plan zero
  have kw := now.move.legal.2.1
  have st := now.stage.kit.stock
  have m := now.stage.cut
  obtain ⟨hh,high,cat,tu⟩ := data.unpack m.source
  have law := registered_offers_at names wood stable cf dt gap kw full data.tbl room.cm.1.1 room.lev
    room.dm now.stage.returns st data.gx hh high cat tu
  refine ⟨β,C,B,view,p,full,x,cut,xe,H,vm,sub,node,lo,hi,record,?_⟩
  intro y yd
  obtain ⟨ξ,v,ans,stamp,_⟩ := go _ yd
  have iss := issue_registered law m st.tree view.ib view.bd view.ina view.cx view.wc view.bx view.wb
    xe vm node record ans
  exact ⟨ξ,v,ans,stamp,archive_reply wood names rank sv linked stable pref old past nonzero vm node stamp view cut full ans iss⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

