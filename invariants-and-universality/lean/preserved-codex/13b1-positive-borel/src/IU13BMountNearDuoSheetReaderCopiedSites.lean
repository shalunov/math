import IU13BMountNearDuoSheetReaderCopyDomain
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

theorem PlaceTable.transport (cf : M.Cofinality μ μ) (wm : M.mem M.omega μ)
    (lev : levels M μ V) (el : Elementary M (M.app V μ) Y j)
    (src : Cut.LocalStock M (M.app V μ)) (dst : Cut.LocalStock M Y)
    (qx : M.mem Q (M.app V μ)) (px : M.mem π (M.app V μ)) (dx : M.mem D (M.app V μ))
    (ok : DefaultEmpty M) (ix : Calculus.TruthCodes M (M.app V μ) Q B I)
    (inc : Inaccessible M d) (v : levels M d W) (bb : M.mem B (M.app W d))
    (sub : M.sub (M.app W d) (M.app V μ)) (fix : ∀ k, M.mem k (M.app W d) → M.app j k = k)
    (low : ∀ i, M.mem i M.omega → M.mem (M.app L i) (M.app W d))
    (orig : OriginalTreeDiagram M L T J F) (tbl : PlaceTable M L T J π Q D)
    (pos : CopyPosition M L T J (M.app j π) (M.app j Q) i f) (fy : M.mem f Y) :
    M.atPair (M.app j D) i f := by
  have tr := v.trans inc.1.1 (at_top _ _)
  have zero := M.laws.infinity.1.1
  have iw := pos.1
  have ii := tr _ (Rule5.rank_omega_mem inc v) _ iw
  have u₀ := low _ zero
  have a := low _ iw
  obtain ⟨h,e⟩ := orig.arrow _ _ zero iw pos.2.1
  have hw := Rule5.rank_map_mem inc v u₀ a (orig.admissible _ _ _ zero iw pos.2.1 e).1
  obtain ⟨H,hb,dir⟩ := directory ok ix inc v a bb
  have law := StoreAt.from_domain src (sub _ a) qx (sub _ hb) ix dir
    (fun _ ef r => PlaceTable.read orig tbl iw pos.2.1 e ef r)
  have shifted := law.shift el src.stock.trans dst.stock.trans (sub _ u₀) (sub _ a)
    qx (sub _ hw) px (sub _ hb) ix.inside dx (sub _ ii)
  rw [fix _ u₀,fix _ a,fix _ hw,fix _ hb,fix _ ii] at shifted
  have ef := pos.2.2.1
  exact shifted _ fy ef.1 ((Faithful.exact ef.1).mpr ef.2.1) (reads_position orig pos e)
    (Directory.examine cf wm lev el dst.stock.trans qx dst dir ix (fun _ kb => fix _ (tr _ bb _ kb)) ef)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


