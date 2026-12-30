import IU13BMountNearDuoSheetReaderSpine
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

variable {π Q Λ Ψ Δ Ξ : M.obj}
variable (c₁ : Counted M X A B f)
variable (lm : M.Map L M.omega Y) (la : M.mem L A) (ya : M.mem Y A)

variable (ja : M.mem J A) (orig : OriginalTreeDiagram M L O J F)
variable (spine : Spine M A f L Ξ)

include c₁ lm la ja orig spine in
theorem Spine.commute (iw : M.mem i M.omega) (jw : M.mem j M.omega)
    (step : TreeStep M O i j) (a : StageArrow M J i j g) :
    StageArrow M (M.app f J) i j (M.app f g) ∧
    ∀ x, M.mem x (M.app (M.app f L) i) →
      M.app (M.app Ξ j) (M.app (M.app f g) x) = M.app g (M.app (M.app Ξ i) x) := by
  obtain ⟨ga,im⟩ := c₁.preserve_arrow ja iw jw orig a
  have m := (orig.admissible _ _ _ iw jw step a).1
  have ia := c₁.value la (c₁.cut.hull.digits _ iw) lm iw
  have ka := c₁.value la (c₁.cut.hull.digits _ jw) lm jw
  refine ⟨im,?_⟩
  intro x xi
  have l := spine.lower _ iw x xi
  have h := ((spine.raised _ iw).1.2 _ xi).1
  have ev := c₁.eval ga ia ka m l.1 h
  rw [l.2] at ev
  rw [ev]
  exact spine.higher _ jw _ (c₁.value ga l.1 m h) (m.2 _ h).1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

