import IU13BMountNearDuoSheetReaderHullEntries
import IU13BMountNearDuoSheetReaderHullArrow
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

theorem Counted.read_arrow (ja : M.mem J A) (ia : M.mem i A) (ka : M.mem k A) (ga : M.mem g A) :
    StageArrow M (M.app f J) (M.app f i) (M.app f k) (M.app f g) ↔ StageArrow M J i k g := by
  have a := c₁.cut.hull.pairs _ _ ia ka
  have b := c₁.cut.graph_entry ja a ga
  rw [c₁.cut.ordered a] at b
  constructor
  · rintro ⟨_,rfl,h⟩
    exact ⟨_,rfl,b.mp h⟩
  rintro ⟨_,rfl,h⟩
  exact ⟨_,rfl,b.mpr h⟩

theorem Counted.preimage (ja : M.mem J A) (h : StageArrow M (M.app f J) i j g) :
    ∃ u v w, M.mem u A ∧ M.mem v A ∧ M.mem w A ∧ StageArrow M J u v w ∧
      M.app f u = i ∧ M.app f v = j ∧ M.app f w = g := by
  obtain ⟨_,rfl,h⟩ := h
  have m := cell c₁.cut.transitive (c₁.cut.maps.1.2 _ ja).1 h
  have t := ordered_parts c₁.cut.transitive m.1
  obtain ⟨u,ua,rfl⟩ := c₁.cut.maps.2 _ t.1
  obtain ⟨v,va,rfl⟩ := c₁.cut.maps.2 _ t.2
  obtain ⟨w,wa,rfl⟩ := c₁.cut.maps.2 _ m.2
  exact ⟨_,_,_,ua,va,wa,(c₁.read_arrow ja ua va wa).mp ⟨_,rfl,h⟩,rfl,rfl,rfl⟩

theorem Counted.preimage_at (ja : M.mem J A) (iw : M.mem i M.omega) (jw : M.mem j M.omega)
    (h : StageArrow M (M.app f J) i j g) : ∃ w, M.mem w A ∧ StageArrow M J i j w ∧ M.app f w = g := by
  obtain ⟨u,v,w,ua,va,wa,z,t,s,e⟩ := c₁.preimage ja h
  obtain rfl := c₁.cut.injective _ _ ua (c₁.cut.hull.digits _ iw) (t.trans (c₁.cut.digit iw).symm)
  obtain rfl := c₁.cut.injective _ _ va (c₁.cut.hull.digits _ jw) (s.trans (c₁.cut.digit jw).symm)
  exact ⟨w,wa,z,e⟩

theorem Counted.preserve_arrow (ja : M.mem J A) (iw : M.mem i M.omega) (jw : M.mem j M.omega)
    (orig : OriginalTreeDiagram M L O J F) (h : StageArrow M J i j g) :
    M.mem g A ∧ StageArrow M (M.app f J) i j (M.app f g) := by
  have ia := c₁.cut.hull.digits _ iw
  have ka := c₁.cut.hull.digits _ jw
  have ga : M.mem g A := by
    obtain ⟨_,rfl,z⟩ := h
    obtain ⟨g',h',a⟩ := c₁.lookup _ _ ja (c₁.cut.hull.pairs _ _ ia ka) ⟨_,z⟩
    rwa [orig.unique i j g g' ⟨_,rfl,z⟩ ⟨_,rfl,a⟩]
  have b := (c₁.read_arrow ja ia ka ga).mpr h
  rw [c₁.cut.digit iw,c₁.cut.digit jw] at b
  exact ⟨ga,b⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

