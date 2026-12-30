import IU13BMountNearDuoSheetReaderLandingRank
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
variable {N : M.obj}

theorem Workshop.target
    (w : Workshop M Z Y F H τ ρ δ β C L)
    (row : IndexedRow M Z Y N F H τ η k ρ B)
    (el : Elementary M Z N k)
    (src : RegularCut M N α U A) (drop : M.mem ρ α)
    (cut : RegularCut M P b H Y) (db : M.mem δ b)
    (p : Local M P) (ina : RankInaccessibleAt M P ρ)
    (into : M.sub L N) :
    M.atPair U ρ L ∧ Capacity.Limit M N ρ := by
  obtain ⟨l,r,E,F',S,T,T₀,R,G,_,_,jump,_,_,_,_,_,_,_,ts,plane,cs⟩ := row
  obtain ⟨θ,D,I,J,kt,_,dc,kl,lo,mid,sz,_,ag⟩ := w.inner
  obtain ⟨K,⟨wd,_,_,V,room,_⟩,_,small⟩ := w.room
  obtain ⟨wr,_,atL,H',old,_⟩ := w.actual.2.2.2.2.2
  have wt := lo.hist.ord.1 _ kt _ w.actual.1
  have y := cut.relative_local p (cut.hist.ord.1 _ db _ wd)
  have tl := lo.hist.transitive (at_top _ _) lo.top _ kl
  obtain ⟨hit,_,big,rb,cp⟩ := issued_landing src drop old into wr lo wt sz y
    (cut.hist.bounds cut.top cut.lim) mid.inner kt ag ts plane cs el jump room wd
    (small D dc tl E ts.unary)
  have rp := cut.hist.ord.1 _ db _ w.below
  have h := cut.hist.lower rp
  obtain ⟨lim,reg⟩ := regular_at p.toFragment h.height ina wr
  have base : RegularCut M P ρ H L := ⟨h,atL,lim,reg⟩
  exact ⟨hit,capacity_at_landing src drop base p ina wr into big
    (plane.loc.up el src.hist.trans) rb (p.trans _ cut.inner _ cp)⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


