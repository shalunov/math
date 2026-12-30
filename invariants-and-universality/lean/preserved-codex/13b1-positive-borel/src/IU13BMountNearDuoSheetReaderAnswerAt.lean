import IU13BMountNearDuoSheetReaderAcrossReply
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
def AnswerAt (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog Table d u R μ V X f h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (i P F A β C B : M.obj) :=
  ∃ p, AcrossRanks a₁ (M.succ r₁.k) p Witness.query ∧
  ∃ x, Shorter e₁ r₁.k r₁.u i x ∧ Entered e₁ F i r₁.k x ∧
  ∃ H, M.Map H r₁.k (M.app F Γ) ∧ M.sub A H ∧
    M.mem (M.ordered (M.ordered r₁.s r₁.t) H) (M.app F Tree) ∧
    Live M M.empty M.omega (M.app F Tower) (M.app F a₁.sats) (M.app F e₁.lang)
      (M.app F e₁.payload) (M.app F Tree) r₁.k H r₁.u (M.app F νL) ∧
    Live M M.empty M.omega (M.app F Tower) (M.app F a₁.sats) (M.app F e₁.lang)
      (M.app F e₁.payload) (M.app F Tree) r₁.k H r₁.u (M.app F νH) ∧
    LowerRecord M M.empty M.omega (M.app F Tower) (M.app F a₁.sats) (M.app F e₁.lang)
      (M.app F e₁.payload) (M.app F Table) (M.app F Tree) r₁.k H (M.app F νH)
      (M.succ (M.app F νH)) x i (M.app e₁.payload x) (M.succ r₁.k) ∧
    ∀ z, M.mem z δ → ∃ y ξ v, M.mem z y ∧ Returned e₁ F Catalog r₁.k r₁.s r₁.t H i x y ξ v ∧
      MarkedReply e₁ r₁.k v ξ ∧ IssuedFrom p₀ I₀ E₀ Γ Catalog Table P r₁.n r₁.k r₁.s r₁.t v ξ H ∧
      AcrossReply p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ P F r₁ i β C B x p v ξ

variable {root : M.obj}
theorem answer_at (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (rt : M.atPair a₁.marks (M.ordered M.empty M.empty) root)
    (stable : Stable a₁) (rank : AllRanks e₁ J E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (linked : Attached e₁) (pref : Preferred p₀ I₀ E₀)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (ht : M.mem (triple M νL) (M.succ θ))
    (now : Tracked p₀ I₀ E₀ d u R μ V X f h₀ r₁ i)
    (log : FileAt p₀ I₀ E₀ Γ Catalog Table X f h₀ r₁.n i) (nz : r₁.n ≠ M.empty)
    (word : LiftedWord p₀ I₀ E₀ Γ Catalog Table E U T α O P F i r₁ A)
    (pair : PairRanks M δ i X P I η β C B) :
    AnswerAt p₀ I₀ E₀ Γ Catalog Table d u R μ V X f h₀ r₁ i P F A β C B := by
  obtain ⟨x,cut,xe,H,vm,sub,node,lo,hi,record,go⟩ := word.matching names wood sv agree
    present tree empty rt stable rank gap now.valid
  obtain ⟨issuer,space,data,_⟩ := word
  have kw := now.valid.move.legal.2.1
  obtain ⟨p,full⟩ := Witness.compile a₁ (M.laws.infinity.1.2 _ kw)
  have st := issuer.kit.stock
  have m := issuer.cut
  obtain ⟨hh,high,cat,tu⟩ := data.unpack m.source
  have law := registered_offers_at names wood stable cf dt gap kw full data.tbl space.cm.1.1 space.lev
    space.dm issuer.returns st data.gx hh high cat tu
  refine ⟨p,full,x,cut,xe,H,vm,sub,node,lo,hi,record,?_⟩
  intro z zd
  obtain ⟨y,yd,zy,ey⟩ := IU13B1.Dom.above_both a₁.inc zd m.below
  obtain ⟨ξ,v,ans⟩ := go _ yd
  have stamp := imprinted stable tree kw ht issuer data vm node ans
  have src : IssuedFrom p₀ I₀ E₀ Γ Catalog Table P r₁.n r₁.k r₁.s r₁.t v ξ H :=
    ⟨α,O,space,data,.inr ⟨nz,F,E,U,T,i,x,y,issuer,(ord_mem a₁.inc.1.1 ans.small).1 _ ans.above _ ey,
      vm,node,ans⟩⟩
  have view := cut_of_pair pair pair.2.1
  have iss := issue_registered law m st.tree view.between view.bound view.right view.cx view.wc'
    view.bx view.wb' xe vm node record ans
  exact ⟨y,ξ,v,zy,ans,stamp,src,across_reply wood names rank sv linked stable pref now log src
    issuer space stamp pair cut full ans iss⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

