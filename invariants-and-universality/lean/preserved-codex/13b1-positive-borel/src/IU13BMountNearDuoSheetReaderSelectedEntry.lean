import IU13BMountNearDuoSheetReaderRecordedEntry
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
variable {r₂ r₃ : Loom.GStarRound M}

structure SelectedEntry (p₀ : Policy e₁ Clock νH) (f X h₀ : M.obj)
    (r₁ r₃ : Loom.GStarRound M) (i τ : M.obj) : Prop where
  atIndex : Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) r₁.l r₃
  prior : M.mem r₁.l r₁.n
  below : M.mem τ i
  marked : MarkedReply e₁ r₃.k r₃.w τ
  entered : Entered e₁ f τ (M.succ r₃.k) r₃.w
  pred : Loom.GStarPred M r₁.k r₃.k r₁.t r₃.t
  exceeds : M.atPair (M.app f e₁.atoms.exceeds) r₁.u r₃.w
  bit : M.app (M.app (M.app f p₀.book.Inputs) h₀) r₁.l = r₃.x
  current : OnImage e₁ f X r₁ r₃

theorem select_marked (names : ExactNames e₁) (rank : AllRanks e₁ L E₀) (sv : RuleSeven e₁)
    (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (past : MarkedTape p₀ f h₀ r₁.n i) (nz : r₁.k ≠ M.empty) :
    ∃ r : Loom.GStarRound M, ∃ τ, SelectedEntry p₀ f X h₀ r₁ r i τ := by
  have m := now.stage.cut
  have k := now.stage.kit
  have s := k.stock
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tail⟩ := now.move.legal
  obtain ⟨_,ln,_⟩ := tail.resolve_left (fun z => nz z.1)
  obtain ⟨r,slot,τ,ti,stamp⟩ := past _ ln
  have ent := recorded_entry names now.stage slot stamp
  obtain ⟨_,pred,edge,bit⟩ := referenced m.arrow m.source m.target s.data k.rows.tape now.move nz slot.saved
  have law := future m s.data s.stock s.dx s.rz s.sz s.lz sv (fun _ ht => (rank.exact ht).2.2)
  have scene := on_image m s.data.d11 s.power law now.move slot.cert pred edge
  exact ⟨r,τ,slot,ln,ti,stamp,ent,pred,edge,bit,scene⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
