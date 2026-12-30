import IU13BMountNearDuoSheetReaderLandingBelow
import IU13BMountNearDuoSheetReaderTargetCut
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

theorem issued_landing (src : RegularCut M N α U A) (drop : M.mem ρ α)
    (old : RegularCut M Y ρ J L) (into : M.sub L N) (wr : M.mem M.omega ρ)
    (lo : RegularCut M Z θ I D) (wt : M.mem M.omega θ) (sz : M.mem (M.succ θ) Z)
    (ty : Local M Y) (byd : Bounds M Y) (dy : M.mem D Y)
    (kt : M.mem τ θ) (ag : AgreeOn M Y Z τ D)
    (ts : SourceTables M Y τ ρ E F H K l r)
    (plane : Plane M Z τ ρ E F H T R N G)
    (cs : Constants M Z τ G M.omega N k) (el : Elementary M Z N k)
    (jump : M.sub ρ (M.app k τ))
    (room : RegularCut M Y δ V B) (wd : M.mem M.omega δ)
    (small : ∀ W, LowTerms M Y τ D ρ E W → NoCofinalMap M Y W δ) :
    M.atPair U ρ L ∧
      ∃ S, RegularCut M N (M.app k θ) S (M.app k D) ∧ M.mem ρ (M.app k θ) ∧ M.mem (M.app k D) Y := by
  have tr := lo.hist.transitive (at_top _ _) lo.top
  obtain ⟨_,_,chart⟩ := ts.cofinal_chart plane.toCarrier plane.loc plane.bounds plane.crit lo.inner
    ty byd dy tr ag (tr _ (lo.ordinals _ kt)) wr (cs.values _ lo.inner) room wd small
  obtain ⟨g,_⟩ := regular_image lo wt el src.hist.trans sz
  have h := (el.mem_iff plane.crit lo.hist.height).mpr kt
  have lt : M.mem ρ (M.app k θ) := by
    rcases ord_compare old.hist.ord (ord_mem g.hist.ord h) with le|l
    · have eq := M.laws.ext _ _ fun x => ⟨jump x,le x⟩
      rwa [eq]
    exact g.hist.ord.1 _ h _ l
  exact ⟨common_landing src drop old into g lt chart.by',_,g,lt,chart.by'⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


