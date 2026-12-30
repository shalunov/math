import IU13BMountNearDuoSheetReaderSelectedEntry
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
variable {r₃ : Loom.GStarRound M}

def IssuerAt (e₁ : Equipped a₁ Tree Subtype High Cap)
    (X i τ w u k b : M.obj) :=
  ∀ z, M.mem z δ → M.mem τ z → RankInaccessibleAt M X z →
    ∀ A, M.mem A X → ∀ B, M.mem B X → WideRank M X z A → WideRank M X τ B →
    ClosedAligned M X M.omega δ A B z τ u i b (M.app a₁.enc M.empty)
      (key a₁ k) (M.app e₁.payload w)

theorem SelectedEntry.issuer (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (now : Guarded p₀ I₀ E₀ d u R (M.app V μ) X f h₀ r₁ i)
    (room : StageRoom M δ θ μ V X)
    (slot : SelectedEntry p₀ f X h₀ r₁ r₃ i τ) :
    ∃ b, AcrossCovers a₁ (M.succ (M.succ r₃.k)) b (Face.oneDown Branch.query) ∧
      IssuerAt e₁ X i τ r₃.w r₁.u r₁.k b := by
  have qw := M.laws.infinity.1.2 _ slot.atIndex.arity
  obtain ⟨b,high⟩ := Branch.upper a₁ (M.laws.infinity.1.2 _ qw)
  obtain ⟨c,cpl,paid⟩ := slot.marked.stamp
  have m := now.stage.cut
  have st := now.stage.kit.stock
  have law := image_envelops names wood stable cf dt qw now.move.legal.2.1 cpl high
    room.cm.1.1 room.lev room.dm m st
  have ent := slot.entered
  have sent := now.book.image
  have dm := image_map m.arrow m.source m.target m.types st.dx m.dom e₁.dm
  have pay := (cell m.target (m.arrow.1.2 _ m.pay).1 ent.2.2.2).2
  have scene := slot.current
  unfold OnImage at scene
  obtain ⟨sp,tp⟩ := scene_words m.target scene
  have issue := law _ ent.1 _ (pair_domain dm ent.2.1).2 _ sent.1 _ (pair_domain dm sent.2.1).2
    ent.2.1 ent.2.2.1 sent.2.1 sent.2.2.1 _ pay _ sp _ tp ent.2.2.2 paid scene
  rw [now.stage.fix] at issue
  exact ⟨b,high,issue⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
