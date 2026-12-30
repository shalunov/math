import IU13BMountNearDuoSheetReaderImageImprint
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

structure MarkedReply (e₁ : Equipped a₁ Tree Subtype High Cap) (k w ξ : M.obj) : Prop where
  small : M.mem ξ δ
  registered : M.mem w e₁.atoms.types
  dom : M.atPair e₁.atoms.domain w ξ
  arity : M.atPair e₁.atoms.arity w (M.succ (M.succ k))
  token : w = Rule5.token M ξ (M.succ k) (M.app e₁.payload w)
  stamp : ∃ c, Coupled a₁ (M.succ k) c (tuning a₁ (M.succ k)) run_test ∧
    M.mem (sample a₁ (M.succ k) c ξ) (M.app e₁.payload w)

theorem imprinted (stable : Stable a₁) (tree : M.mem Tree (M.app Tower νL))
    (kw : M.mem k M.omega) (ht : M.mem (triple M νL) (M.succ θ))
    (stage : StageLevel p₀ I₀ E₀ d u R Z X f)
    (data : PadData e₁ Γ νH Catalog Table Z)
    (vm : M.Map A k (M.app f Γ)) (hit : M.mem (M.ordered (M.ordered s t) A) (M.app f Tree))
    (ans : Returned e₁ f Catalog k s t A i x y ξ w) : MarkedReply e₁ k w ξ := by
  have qw := M.laws.infinity.1.2 _ kw
  have st : M.mem (M.app W M.omega) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨_,a₁.inc.2.1,fun _ h => h⟩
  have kd := tuning_mem a₁ a₁.inc a₁.stages a₁.varδ st qw
  obtain ⟨raw,cpl⟩ := a₁.couple run_test_code kd qw
  have law := image_imprint stable tree kw ht stage data cpl
  have m := stage.cut
  have tx := m.target
  obtain ⟨yx,ax⟩ := ordered_parts tx (tx _ (m.arrow.1.2 _ stage.kit.stock.tree).1 _ hit)
  have px := (cell tx (m.arrow.1.2 _ m.pay).1 ans.entry.2.2.2).2
  have carried := law _ ax vm _ yx _ hit rfl _ ans.entry.1 _ ans.small ans.entry.2.1
    ans.entry.2.2.1 _ px ans.lower
  exact ⟨ans.small,ans.registered,ans.dom,ans.arity,ans.token,raw,cpl,carried⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
