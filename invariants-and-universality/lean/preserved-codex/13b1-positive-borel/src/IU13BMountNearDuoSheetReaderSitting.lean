import IU13BMountNearDuoSheetReaderStageLevel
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

variable {r₂ : Loom.GStarRound M}

structure Sitting (p₀ : Policy e₁ Clock νH) (I₀ E₀ d u R Z X f h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) : Prop where
  stage : StageLevel p₀ I₀ E₀ d u R Z X f
  move : ImageTurn p₀ I₀ E₀ f h₀ r₁
  book : Booked e₁ f r₁ i
  older : M.mem d i
  low : LowRoot e₁ f r₁
  empty : RootStretch e₁ f X r₁ i

theorem sit_all (m : AtCut e₁ d u R Z P h) (stock : Supplies p₀ I₀ E₀ Z)
    (rank : AllRanks e₁ L E₀)
    (now : ImageTurn p₀ I₀ E₀ h y r₂)
    (issued : M.atPair (M.app h e₁.atoms.domain) r₂.u k₀) (bd : M.mem k₀ (M.app h δ)) :
    LowRoot e₁ h r₂ ∧ RootStretch e₁ h P r₂ k₀ := by
  have live := low_root m stock.toResources now
  refine ⟨live,?_⟩
  intro zero
  obtain ⟨g,Ht,gp,hp,sp,test,slots⟩ := root_tested m stock.toResources live zero
  refine ⟨g,Ht,gp,hp,test,slots,?_⟩
  have law := right_at m stock rank
  obtain ⟨_,kw,_,_,ar,_⟩ := now.legal
  have sw := M.laws.infinity.1.2 _ kw
  obtain ⟨t,tu,⟨_,_,bound⟩,keep⟩ :=
    law _ now.accepted _ bd _ sw _ (M.laws.infinity.1.2 _ sw) rfl issued ar
      _ (m.arrow.1.2 _ stock.low).1 _ sp _ gp _ hp rfl
      ((m.arrow.mem_iff stock.dx stock.low).mpr a₁.high) test
  obtain ⟨_,_,_,_,_,_,_,_,_,_,gm,_⟩ := test
  refine ⟨t,tu,?_,bound⟩
  intro i iq
  obtain ⟨x,_,ix,_,_,holds⟩ := keep _ iq
  rwa [map_at gm ix]

theorem sit_next (now : Sitting p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (rank : AllRanks e₁ L E₀) (names : ExactNames e₁)
    (next : StageLevel p₀ I₀ E₀ d u R Z P h)
    (path : Returns e₁ d u R Z P h (M.app W d))
    (arrow : Elementary M X P g)
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀) :
    Sitting p₀ I₀ E₀ d u R Z P h y r₂ k₀ := by
  have kit := next.kit
  have stock := kit.stock
  have book := booked_return path stock.data stock.power kit.under names ans.next ans.issued ans.below
  have tx := now.stage.cut.target
  have ix := (cell tx (now.stage.cut.arrow.1.2 _ now.stage.cut.dom).1 now.book.image.2.1).2
  have lo := arrow.ordinal_sub_image tx next.cut.target ix (ord_mem a₁.inc.1.1 now.book.below)
  obtain ⟨low,empty⟩ := sit_all next.cut stock rank ans.next ans.issued ans.below
  exact ⟨next,ans.next,book,ans.ordinal.1 _ ans.older _ (lo _ now.older),low,empty⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
