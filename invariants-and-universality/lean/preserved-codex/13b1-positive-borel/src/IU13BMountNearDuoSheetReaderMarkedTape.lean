import IU13BMountNearDuoSheetReaderImprinted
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
def MarkedTape (p₀ : Policy e₁ Clock νH) (f h₀ n i : M.obj) :=
  ∀ j, M.mem j n → ∃ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r ∧
    ∃ ξ, M.mem ξ i ∧ MarkedReply e₁ r.k r.w ξ

theorem Passage.marked
    (way : Passage p₀ I₀ E₀ d u R Z X P f h g h₀ r₁ i)
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀)
    (past : MarkedTape p₀ f h₀ r₁.n i)
    (low : M.mem v (M.app g (M.app (M.app f W) i)))
    (reply : BothReplies p₀ h g r₁ i v ξ)
    (stamp : MarkedReply e₁ r₁.k v ξ) :
    MarkedTape p₀ h y r₂.n k₀ := by
  intro j jn
  rw [ans.date] at jn
  rcases (M.mem_succ _ _).mp jn with old | last
  · obtain ⟨r,entry,ρ,ri,marked⟩ := past _ old
    obtain ⟨ix,bx,_⟩ := sitting_level way.now.stage way.now.book.below
    have lo := way.step.ordinal_sub_image way.now.stage.cut.target way.next.cut.target ix
      (ord_mem a₁.inc.1.1 way.now.book.below)
    have up := image_mem way.step way.now.stage.cut.target way.next.cut.target bx entry.lower
    rw [way.fixes _ entry.lower] at up
    exact ⟨shiftOld M g r,⟨way.inheritSlot ans old entry,entry.date,entry.index,entry.arity,entry.word,
      entry.segment,entry.bit,way.rises ans _ up,way.cert (r₃ := r) entry⟩,
      ρ,ans.ordinal.1 _ ans.older _ (lo _ ri),marked⟩
  rw [last]
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  obtain ⟨nw,kw,tm,_,_,_,_,sm,_⟩ := way.now.move.legal
  have bit : (shiftedAtoms e₁ f).X = M.two := by
    change M.app f e₁.atoms.X = _
    rw [e₁.bx,(way.now.stage.cut.nat (q := M.two) tw).2]
  rw [bit] at sm
  obtain ⟨_,_,blank,_,leg,_⟩ := reply
  exact ⟨NativeGstar.withRaw (shiftAnswer M g r₁ v) x,⟨ans.last,nw,way.now.move.pointer,kw,tm,sm,
    ans.bit,way.rises ans _ low,leg.1,leg.2.1,leg.2.2.2.1,leg.2.2.2.2,blank⟩,ξ,ans.newer,stamp⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
