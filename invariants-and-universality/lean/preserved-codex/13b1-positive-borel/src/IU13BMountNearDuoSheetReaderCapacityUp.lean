import IU13BMountNearDuoSheetReaderPadCut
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
variable {N Q : M.obj}

theorem capacity_up (c : RegularCut M Y b H N) (ly : Local M Y)
    (rb : M.mem ρ b) (wr : M.mem M.omega ρ) (cap : Capacity.Limit M N ρ) :
    RankInaccessibleAt M Y ρ := by
  have wb := c.hist.ord.1 _ rb _ wr
  have ln := c.relative_local ly wb
  have rn := c.ordinals _ rb
  have sub := ly.trans _ c.inner
  refine ⟨ord_mem c.hist.ord rb,⟨M.omega,wr,⟨_,M.laws.infinity.1.1⟩,
    fun i iw => ⟨_,M.laws.infinity.1.2 _ iw,at_top _ _⟩⟩,?_⟩
  intro a ar
  have an := ln.trans _ rn _ ar
  constructor
  · rintro ⟨f,fy,m,co⟩
    have fn := within_window c ly wb an rn fy (by
      intro z zf
      obtain ⟨i,ia,rfl⟩ := m.1 _ zf
      exact ⟨_,_,ia,(m.2 _ ia).1,rfl⟩)
    apply cap.regular _ ar f fn m
    intro x xr
    obtain ⟨i,y,ia,_,hit,le⟩ := co _ xr
    exact ⟨i,ia,by rwa [map_at m hit]⟩
  obtain ⟨W,wn,pw⟩ := ln.internal_power an
  obtain ⟨d,f,dr,fn,m,j⟩ := cap.strong a an (Capacity.Fits.ordinal ln rn ar) W wn pw
  refine ⟨W,sub _ wn,?_,d,dr,f,sub _ fn,m,j⟩
  intro x xy
  exact ⟨fun xw => ((pw x).mp xw).2,fun small => (pw x).mpr ⟨c.downward xy an small,small⟩⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


