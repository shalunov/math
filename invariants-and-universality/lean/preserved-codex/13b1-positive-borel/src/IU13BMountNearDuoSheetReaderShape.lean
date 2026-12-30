import IU13BMountNearDuoSheetReaderOld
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
variable {r₂ r₃ : Loom.GStarRound M}

def remap (M : ZFCModel.{0}) (f : M.obj) (r : Loom.GStarRound M) : Loom.GStarRound M :=
  ⟨r.n,r.l,r.k,r.t,M.app f r.u,M.app f r.w,r.x,r.s⟩

theorem Stored.shape (m : AtCut e₁ d u R Z P f) (slot : Stored p₀ h₀ i r₃) :
    moved M f r₃ = remap M f r₃ := by
  obtain ⟨L,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m.below
  have tr := lev.trans m.strong.1.1 (at_top _ _)
  have nat := Rule5.rank_omega_mem m.strong lev
  have low {a : M.obj} (va : M.mem a (M.app L d)) : M.app f a = a :=
    m.fixed _ (by rwa [a₁.stages.agree lev a₁.inc.1.1 (below_top m.below) (at_top _ _)])
  have two := tr _ nat M.two (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))
  have km := tr _ nat _ slot.arity
  unfold moved remap
  rw [(m.nat slot.date).2,(m.nat slot.index).2,(m.nat slot.arity).2,
    low (Rule5.rank_map_mem m.strong lev km nat slot.word),
    low (tr _ two _ slot.bit),low (Rule5.rank_map_mem m.strong lev km two slot.segment)]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
