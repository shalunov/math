import IU13BMountNearDuoSheetReaderStoreShift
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

def PlaceTable (M : ZFCModel.{0}) (L T J π Q D : M.obj) :=
  ∀ t, M.mem t D ↔ ∃ i c, t = M.ordered i c ∧ CopyPosition M L T J π Q i c

theorem PlaceTable.resident (cf : M.Cofinality μ μ) (wm : M.mem M.omega μ)
    (lev : levels M μ V) (bx : M.mem B (M.app V μ)) (qx : M.mem Q (M.app V μ))
    (bound : ∀ i, M.mem i M.omega → M.sub (M.app L i) B)
    (tbl : PlaceTable M L T J π Q D) : M.mem D (M.app V μ) := by
  obtain ⟨S,s⟩ := M.cartesian B Q
  have low := limit_graph cf wm lev bx qx (G := S) (fun _ a => (s _).mp a)
  refine limit_graph cf wm lev (lev.ordinals cf.1.1 (at_top _ _) _ wm) (limit_power cf wm lev low) ?_
  intro t td
  obtain ⟨i,c,rfl,iw,_,el,_⟩ := (tbl _).mp td
  refine ⟨_,_,iw,(M.laws.power_spec _ _).mpr ?_,rfl⟩
  intro z zc
  obtain ⟨x,hx,rfl⟩ := el.1.1 _ zc
  exact (s _).mpr ⟨_,_,bound i iw _ hx,(el.1.2 _ hx).1,rfl⟩

theorem PlaceTable.read (orig : OriginalTreeDiagram M L T J F)
    (tbl : PlaceTable M L T J π Q D) (iw : M.mem i M.omega) (s : TreeStep M T M.empty i)
    (edge : StageArrow M J M.empty i h) (ef : Elementary M (M.app L i) Q f)
    (reads : ReadsOn M (M.app L M.empty) (M.app L i) Q h f π) : M.atPair D i f := by
  refine (tbl _).mpr ⟨_,_,rfl,iw,s,ef,?_⟩
  intro k x a hx
  rw [orig.unique _ _ _ _ a edge]
  have p := (orig.admissible _ _ _ M.laws.infinity.1.1 iw s edge).1.2 _ hx
  have q := ef.1.2 _ p.1
  exact reads _ hx _ p.1 _ q.1 p.2 q.2

theorem reads_position (orig : OriginalTreeDiagram M L T J F)
    (pos : CopyPosition M L T J π Q i f) (edge : StageArrow M J M.empty i h) :
    ReadsOn M (M.app L M.empty) (M.app L i) Q h f π := by
  intro x hx y _ z _ hy hz
  rw [←map_at pos.2.2.1.1 hz,
    ←map_at (orig.admissible _ _ _ M.laws.infinity.1.1 pos.1 pos.2.1 edge).1 hy]
  exact pos.2.2.2 _ _ edge hx

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


