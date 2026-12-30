import IU13BMountNearDuoSheetReaderSquareTrace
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

theorem Landed.agree_below (landed : Landed M X P C Y j d ρ K l t L N g)
    (src : LocalStage M P) (tx : M.isTrans X)
    (cx : M.sub C X) (cp : M.sub C P)
    (large : Shelters M X β C) (small : Shelters M P β C)
    (bound : Bounds M C) (low : Los.Selects M C d)
    (arrow : RelativeMap M C B Y j d ρ L l t)
    (span : Derived.IndexedSpan M C d ρ j C L) (wr : M.mem M.omega ρ)
    (yp : M.mem Y P) (lp : M.mem L P) (cover : Shelters M P ρ L)
    (oρ : M.Ordinal ρ) (ir : M.mem i ρ) : AgreeOn M P N i i := by
  obtain ⟨I,J,D,A,E,F,H,S,T,R,G,_,_,_,_,kit,_,tab,_,plane,co⟩ := landed.records
  have dc := kit.crit
  have agree := within_rank small cp dc dc
  obtain ⟨T',R',Z,G',f,m,el,co'⟩ := Derived.later_plane tab src.loc src.bounds src.lists
    kit.source bound dc low wr agree
  obtain ⟨c,fac⟩ := kit.factor m
  obtain ⟨common,fixed⟩ := fac.fixes m.trans arrow.closure (kit.cover m fac span (fun _ h => h))
  obtain ⟨U,uc,bank⟩ := square_bank large dc
  have image := square_bank_image landed.arrow tx landed.trans (cx _ dc) (cx _ uc) bank
  have eq := wide_constants tab src small large wr cp cx m plane el landed.arrow co' co uc
  have uz := (el.1.2 _ uc).1
  rw [eq] at uz
  exact square_trace src.loc yp fac common fixed cover lp landed.shared m.trans uz image
    landed.jump ir oρ
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
