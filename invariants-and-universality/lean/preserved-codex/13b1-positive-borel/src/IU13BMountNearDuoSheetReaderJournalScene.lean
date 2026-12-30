import IU13BMountNearDuoSheetReaderJournalStart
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

def Recalled (p₀ : Policy e₁ Clock νH) (f X h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) :=
  r₁.k ≠ M.empty →
  ∃ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) r₁.l r ∧
    Loom.GStarPred M r₁.k r.k r₁.t r.t ∧
    M.atPair (M.app f e₁.atoms.exceeds) r₁.u r.w ∧
    M.app (M.app (M.app f p₀.book.Inputs) h₀) r₁.l = r.x ∧ OnImage e₁ f X r₁ r

theorem recall_scene (rank : AllRanks e₁ L E₀) (sv : RuleSeven e₁)
    (now : Sitting p₀ I₀ E₀ d u R Z X f h₀ r₁ i) (past : Journal p₀ f h₀ r₁.n i) :
    Recalled p₀ f X h₀ r₁ i := by
  intro nz
  have m := now.stage.cut
  have k := now.stage.kit
  have s := k.stock
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tail⟩ := now.move.legal
  obtain ⟨_,ln,_⟩ := tail.resolve_left (fun z => nz z.1)
  obtain ⟨r,slot⟩ := past _ ln
  obtain ⟨_,pred,edge,bit⟩ := referenced m.arrow m.source m.target s.data k.rows.tape now.move nz slot.saved
  have law := future m s.data s.stock s.dx s.rz s.sz s.lz sv (fun _ ht => (rank.exact ht).2.2)
  exact ⟨r,slot,pred,edge,bit,on_image m s.data.d11 s.power law now.move slot.cert pred edge⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
