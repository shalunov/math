import IU13BMountNearDuoSheetReaderHullMap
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

theorem Counted.unpack (ra : M.mem R A) (xy : M.atPair (M.app f R) x y) :
    ∃ u v, M.mem u A ∧ M.mem v A ∧ M.atPair R u v ∧ M.app f u = x ∧ M.app f v = y := by
  have sides := cell c₁.cut.transitive (c₁.cut.maps.1.2 _ ra).1 xy
  obtain ⟨u,ua,rfl⟩ := c₁.cut.maps.2 _ sides.1
  obtain ⟨v,va,rfl⟩ := c₁.cut.maps.2 _ sides.2
  exact ⟨u,v,ua,va,(c₁.cut.graph_entry ra ua va).mp xy,rfl,rfl⟩

theorem Counted.extract (ra : M.mem R A) (xa : M.mem x A)
    (xy : M.atPair (M.app f R) (M.app f x) y) :
    ∃ v, M.mem v A ∧ M.atPair R x v ∧ M.app f v = y := by
  obtain ⟨u,v,ua,va,h,e,t⟩ := c₁.unpack ra xy
  obtain rfl := c₁.cut.injective _ _ ua xa e
  exact ⟨v,va,h,t⟩

theorem Counted.row (ra : M.mem R A) (iw : M.mem i M.omega)
    (xy : M.atPair (M.app f R) i y) :
    ∃ v, M.mem v A ∧ M.atPair R i v ∧ M.app f v = y :=
  c₁.extract ra (c₁.cut.hull.digits _ iw) (by rwa [c₁.cut.digit iw])

theorem Counted.natural (ra : M.mem R A) (iw : M.mem i M.omega) (jw : M.mem j M.omega) :
    M.atPair (M.app f R) i j ↔ M.atPair R i j := by
  have eq := c₁.cut.graph_entry ra (c₁.cut.hull.digits _ iw) (c₁.cut.hull.digits _ jw)
  rwa [c₁.cut.digit iw,c₁.cut.digit jw] at eq

theorem Counted.nth (ra : M.mem R A) (ya : M.mem Y A)
    (m : M.Map R M.omega Y) (iw : M.mem i M.omega) :
    M.app (M.app f R) i = M.app f (M.app R i) := by
  have eq := c₁.eval ra c₁.cut.hull.nat ya m (c₁.cut.hull.digits _ iw) iw
  rwa [c₁.cut.digit iw] at eq
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

