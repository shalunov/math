import IU13BMountNearDuoSheetReaderSitting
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

theorem accepted_cut (rank : AllRanks e₁ L E₀)
    (accepted : M.mem u E₀) (dom : M.atPair e₁.atoms.domain u i) :
    Inaccessible M i := by
  obtain ⟨_,all,k,β,g,kw,ar,bt,db,gm,_,_,truth⟩ := rank.exact accepted
  have qw := M.laws.infinity.1.2 _ kw
  have moves := all β bt db _ _ _ dom qw ar gm truth
  obtain ⟨α,E,t,p,it⟩ := moves.extract bt db a₁.inc.2.1
  obtain ⟨P,T,c,j,a,C₀,x,C,B,low⟩ := it.lower_image bt db qw gm
  have s := low.map
  obtain ⟨V,lev⟩ := a₁.stages.restrict a₁.inc.1.1 it.inside
  have eq := a₁.stages.agree lev a₁.inc.1.1 (below_top it.inside) (at_top _ _)
  have el := s.elementary
  have strength := s.strength
  rw [eq] at el strength
  have tx := lev.trans it.inaccessible.1.1 (at_top _ _)
  obtain ⟨f,m,tr,_,read⟩ := Derived.lower_power el tx s.transitive strength
    (fun _ => Rule5.rank_power_mem it.inaccessible lev)
  have ix := lev.ordinals it.inaccessible.1.1 (at_top _ _) _ it.critical
  exact Derived.inaccessible_critical it.inaccessible lev it.critical m tr
    (by rw [read _ ix]; exact s.critical)
    (fun b bi => (read _ (tx _ ix _ bi)).trans (s.fixed _ bi))

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
