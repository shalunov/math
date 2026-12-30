import IU13BMountNearDuoSheetReaderScene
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
theorem scene_source (st : Cut.LocalStock M Z)
    (rz : M.mem Tower Z) (sz : M.mem a₁.sats Z) (lz : M.mem e₁.lang Z)
    (pz : M.mem e₁.payload Z) (db : M.mem δ β) (wt : M.mem w e₁.atoms.types)
    (ut : M.mem u e₁.atoms.types) (kw : M.mem k M.omega) (qw : M.mem q M.omega)
    (c : Crossing e₁ w u p q (triple M β) (M.succ β) args σ f h)
    (tree : M.app h M.empty = M.app f M.empty) (last : M.app h (M.succ k) = β)
    (ind : Indexed M k h) (node : Current.NodeAt M k s t h) :
    Scene M Z M.empty M.omega δ Tower a₁.sats e₁.lang e₁.payload w u p q k s t := by
  have tx := st.stock.trans
  have levelsAt := a₁.lev.1.choose_spec
  obtain ⟨lz',v⟩ := cell tx rz (levelsAt.2 _ c.oldLevel).2
  obtain ⟨iz,l⟩ := cell tx rz (levelsAt.2 _ c.nextLevel).2
  have jz := tx _ lz' _ (at_top M (M.succ (M.succ β)))
  have bz := tx _ iz _ (at_top M β)
  have az := st.assignment l qw c.am
  have πz := st.assignment (tx _ st.stock.nat _ qw) qw c.pr.1
  have fz := all_lists_below st.lists (tx _ v) _ c.fm
  have hz := all_lists_below st.lists (tx _ l) _ c.hm
  exact ⟨β,bz,_,iz,_,jz,_,lz',_,v,_,l,_,az,_,πz,_,fz,_,hz,db,rfl,rfl,rfl,c.size,
    test_source tx sz lz pz wt c.oldLevel c.fm c.oldTruth,
    test_source tx sz lz pz ut c.nextLevel c.hm c.nextTruth,
    spell c qw,site_source tx l kw c tree last ind node⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
