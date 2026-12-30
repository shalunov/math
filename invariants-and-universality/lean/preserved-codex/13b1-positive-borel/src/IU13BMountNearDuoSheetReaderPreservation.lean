import IU13BMountNearDuoSheetReaderRetention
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
variable {π H' γ N Q Q' α' D' : M.obj}

theorem CutSquare.preservation (sq : CutSquare M X Z Q A b α F J g)
    (lx : Local M X) (ly : Local M Q)
    (wb : M.mem M.omega b) (supply : GradeSupply M Q M.omega δ)
    (src : RegularCut M (M.app g Z) α U A)
    (drop : M.mem ρ α) (low : M.atPair U ρ L)
    (cap : Capacity.Limit M (M.app g Z) ρ) (rd : M.mem ρ δ)
    (old : Window M Y H ρ L)
    (common : ∀ x, M.mem x L → M.app s x = M.app σ x) :
    Preservation M δ Y H A J ρ L σ s := by
  have sn := local_next lx sq.cut.hist.height
  obtain ⟨img,_⟩ := regular_image sq.cut wb sq.arrow ly.trans sn
  have rb := img.hist.ord.1 _ sq.decline _ drop
  have ina := capacity_up img ly rb old.1 cap
  obtain ⟨U',c,_,hits⟩ := sq.target_cut ly wb sn
  have top := (hits _ (below_top drop) L).mp (same_level src c drop low)
  obtain ⟨I,h,p,agree⟩ := inside_history sq.later ly drop top
  have sub := ly.trans _ sq.later.inner
  obtain ⟨lim,reg⟩ := regular_at ly.toFragment (sub _ h.height) ina old.1
  refine ⟨rd,old,⟨old.1,sq.later.ordinals _ (sq.later.lim _ drop),top,I,
    ⟨h,p,lim,fun _ a => reg _ (sub _ a)⟩,agree⟩,?_,common⟩
  intro u ur wu
  obtain ⟨a,ar,r⟩ := supply _ rd ina _ ur wu
  exact ⟨a,ar,grade_in r sub⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


