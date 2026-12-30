import IU13BMountNearDuoSheetReaderOddMembers
import IU13BMountNearDuoSheetReaderHullCell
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
open IU13B2.Dyadic
variable {φ ψ : M.obj → Prop} {ℓ : List Formula} {env : Nat → M.obj}

variable {Q₀ X₀ Z₀ : M.obj}
variable (c₁ : Counted M X A B f)
include c₁

theorem Counted.at_odd (tree : OriginalTreeDiagram M L O J F)
    (rows : Current.OddRows M L O J I W G T p) (sub : M.sub I M.omega)
    (lm : M.Map L M.omega Y)
    (la : M.mem L A) (ja : M.mem J A) (wa : M.mem W A) (ga : M.mem G A) (ia : M.mem I A)
    (ta : M.mem T A) (pa : M.mem p A)
    (ii : M.mem i I) (edge : StageArrow M (M.app f J) M.empty i g) :
    ∃ s t u, M.app (M.app f W) i = M.ordered (M.ordered s t) u ∧
      M.sub s (M.app g (M.app f p)) ∧ Current.At M (M.app g (M.app f T)) s t u := by
  have iw := sub _ ii
  have zw := M.laws.infinity.1.1
  obtain ⟨v,va,h,rfl⟩ := c₁.preimage_at ja zw iw edge
  obtain ⟨s,t,u,e,b,hit⟩ := rows.node i v ii h
  obtain ⟨sa,bt,cu,eq⟩ := c₁.node_image wa ga ia sub rows.rows ii e
  have m := (tree.admissible _ _ _ zw iw (.inr (rows.index _ ii)) h).1
  have src := c₁.value la (c₁.cut.hull.digits _ zw) lm zw
  have tgt := c₁.value la (c₁.cut.hull.digits _ iw) lm iw
  rw [c₁.eval va src tgt m pa rows.tape, c₁.eval va src tgt m ta rows.tree]
  refine ⟨_,_,_,eq,c₁.sub (c₁.value va pa m rows.tape) sa b,?_⟩
  have a := c₁.cut.hull.pairs _ _ (c₁.cut.hull.pairs _ _ sa bt) cu
  have x := (c₁.mem a (c₁.value va ta m rows.tree)).mpr hit
  unfold Current.At
  rwa [(c₁.triple a).2.2.2] at x
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

