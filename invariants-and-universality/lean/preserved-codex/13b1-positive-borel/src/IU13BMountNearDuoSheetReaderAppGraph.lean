import IU13BMountNearDuoSheetReaderPlayPlan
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
open IU11121.Forcing IU11121.Extension
def DefaultEmpty (M : ZFCModel.{0}) :=
  ∀ a b, ¬(∃! c, M.atPair a b c) → M.app a b = M.empty

theorem extension_default {V₀ : ZFCModel.{0}} {ord : IU11121.Forcing.Order V₀.toSets}
    (pres : Presentation ord) {filter : Set V₀.obj} (gen : Generic ord filter) :
    DefaultEmpty (extension pres gen) := by
  intro a b none
  change IU11121.Extension.app pres gen a b = check pres gen V₀.empty
  unfold IU11121.Extension.app
  exact dite_eq_right none

theorem DefaultEmpty.graph (ok : DefaultEmpty M) (f x y : M.obj) :
    y = M.app f x ↔
    (M.atPair f x y ∧ ∀ z, M.atPair f x z → z = y) ∨
    (y = M.empty ∧ ¬∃ b, M.atPair f x b ∧ ∀ z, M.atPair f x z → z = b) := by
  constructor
  · rintro rfl
    by_cases h : ∃! b, M.atPair f x b
    · obtain ⟨b,edge,unique⟩ := h
      rw [M.laws.application _ _ _ edge unique]
      exact .inl ⟨edge,unique⟩
    exact .inr ⟨ok _ _ h,h⟩
  rintro (⟨edge,unique⟩ | ⟨rfl,none⟩)
  · exact (M.laws.application _ _ _ edge unique).symm
  exact (ok _ _ none).symm
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
