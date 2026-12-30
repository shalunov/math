import IU13BMountNearDuoSheetReaderNextMove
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

structure Ascending (p₀ : Policy e₁ Clock νH) (I₀ E₀ f h g h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (v flag want x y : M.obj) (r₂ : Loom.GStarRound M) (i ξ k₀ : M.obj) :
    Prop extends NextMove p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ where
  previous : M.app (M.app h p₀.book.Prev) y = M.app g r₁.u
  issued : M.atPair (M.app h e₁.atoms.domain) r₂.u k₀
  below : M.mem k₀ (M.app h δ)
  ordinal : M.Ordinal k₀
  older : M.mem (M.app g i) k₀
  newer : M.mem ξ k₀

theorem ascending (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z)

    (dx : M.mem δ Z)
    (dom : M.atPair (M.app f e₁.atoms.domain) r₁.u i)
    (lt : M.mem ξ (M.app g i))
    (nxt : NextMove p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂) :
    ∃ k₀, Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀ := by
  have now := nxt.next
  have eq := now.date.symm.trans nxt.date
  have inside : M.mem r₁.n (M.app (M.app h p₀.book.Length) y) := by rw [eq]; exact at_top _ _
  obtain ⟨_,_,_,_,read⟩ := tape_at m₁.arrow m₁.source m₁.target o rows.tape now.hist inside nxt.last
  have prev : M.app (M.app h p₀.book.Prev) y = M.app g r₁.u := read eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨k',issued,alt⟩,_⟩ := now.legal
  have nz : r₂.n ≠ M.empty := fun zero =>
    M.laws.empty_spec _ ((nxt.date.symm.trans zero) ▸ (at_top M r₁.n))
  obtain ⟨_,i',pr,less⟩ := alt.resolve_left (fun h => nz h.1)
  have up := image_entry step m₀.target m₁.target (m₀.arrow.1.2 _ m₀.dom).1 dom
  rw [←comp _ m₀.dom] at up
  rw [prev] at pr
  have dm := image_map m₁.arrow m₁.source m₁.target m₁.types dx m₁.dom e₁.dm
  have ie := (map_at dm pr).symm.trans (map_at dm up)
  rw [ie] at less
  have bd := (pair_domain dm issued).2
  have ord := ord_mem (image_ordinal m₁.arrow m₁.source m₁.target dx a₁.inc.1.1) bd
  exact ⟨k',nxt,prev,issued,bd,ord,less,ord.1 _ less _ lt⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
