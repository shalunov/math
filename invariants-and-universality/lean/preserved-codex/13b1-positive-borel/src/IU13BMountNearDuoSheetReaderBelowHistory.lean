import IU13BMountNearDuoSheetReaderInwardRank
import IU13BMountNearDuoSheetReaderRegistered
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
variable {Q : M.obj}

/-- A lower history actually in the selected rank, built by choice in its parent. -/
theorem inside_history (c : RegularCut M X b H Q) (loc : Local M X)
    (ab : M.mem α b) (top : M.atPair H α C) :
    ∃ J, History M Q α J ∧ M.atPair J α C ∧
      ∀ i, M.mem i (M.succ α) → ∀ y, M.atPair J i y ↔ M.atPair H i y := by
  have sb := c.lim _ ab
  have sq := c.ordinals _ sb
  have sub := c.hist.trans _ c.inner
  obtain ⟨U,atU⟩ := c.hist.exists_at (below_top sb)
  have uq := (c.hist.below (at_top _ _) c.top sb atU).1
  have lo := c.hist.lower ab
  have adm : AdmittedTest M (graphIn M) :=
    graphIn_adm M 2 4 5 (by decide) (by decide) (by decide)
  obtain ⟨J,jx,m,read⟩ := loc.choice _ adm _ (sub _ sq) _ (sub _ uq) _ c.hist.book (by
    intro i hi
    obtain ⟨y,p⟩ := lo.exists_at hi
    exact ⟨_,(c.hist.below (below_top sb) atU hi p).1,
      (graphIn_iff loc.trans c.hist.book (loc.trans _ (sub _ sq) _ hi)
        (edge_mem loc.trans c.hist.book p)).mpr p⟩)
  obtain ⟨i,ib,Z,iz,stock⟩ := c.map_level loc.toFragment sq uq
  have jq := (c.hist.below (at_top _ _) c.top ib iz).2 _ (stock _ jx m)
  have agree (i) (hi : M.mem i (M.succ α)) (y) : M.atPair J i y ↔ M.atPair H i y := by
    have a := (graphIn_iff loc.trans c.hist.book (loc.trans _ (sub _ sq) _ hi)
      (loc.trans _ (sub _ uq) _ (m.2 _ hi).1)).mp (read _ hi)
    exact ⟨fun p => map_at m p ▸ a,fun p => lo.unique hi a p ▸ (m.2 _ hi).2⟩
  refine ⟨J,⟨c.hist.transitive (at_top _ _) c.top,lo.ord,c.ordinals _ ab,jq,?_⟩,
    (agree _ (at_top _ _) _).mpr top,agree⟩
  intro j hj
  refine ⟨⟨_,(m.2 _ hj).2⟩,?_⟩
  intro D jd y yq
  rw [lo.read hj ((agree _ hj _).mp jd) (sub _ yq)]
  refine exists_congr fun k => and_congr_right fun kj => exists_congr fun D => ?_
  rw [agree k ((next_ordinal lo.ord).1 _ hj _ kj)]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


