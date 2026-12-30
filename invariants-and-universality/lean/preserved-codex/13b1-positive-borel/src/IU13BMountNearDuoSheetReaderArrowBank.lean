import IU13BMountNearDuoSheetReaderLineBank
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (tree : Grove M L O J)
include tree
theorem Grove.arrows :
    ∃ T F, (∀ i j f, StageArrow M T i j f ↔ Line M L O J i j f) ∧
      ∀ i j f, StageArrow M T i j f → M.mem f F := by
  obtain ⟨_,F,_,bound⟩ := tree.measure
  obtain ⟨A,pair⟩ := M.cartesian M.omega M.omega
  let Q := fun a f => ∃ i j, a = M.ordered i j ∧ Line M L O J i j f
  have code : CodeWith M (fun q => Q (q 1) (q 0)) := by
    unfold Q
    iterate 2 apply CodeWith.some
    apply CodeWith.both
    · exact (param_var M 3).eq ((param_var M 1).ordered (param_var M 0))
    exact code_line tree.ok L O J 1 0 2
  obtain ⟨T,rel⟩ := CodeWith.rel (Q := Q) code A F
  have exacts (i j f) : StageArrow M T i j f ↔ Line M L O J i j f := by
    constructor
    · rintro ⟨_,rfl,h⟩
      obtain ⟨_,_,a,b,e,l⟩ := relation_extent rel h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact l
    intro l
    have aa := (pair (M.ordered i j)).mpr ⟨_,_,l.1,l.target,rfl⟩
    exact ⟨_,rfl,(rel.2 _ _ aa (bound i j f l)).mpr ⟨_,_,rfl,l⟩⟩
  exact ⟨T,F,exacts,fun i j f h => bound _ _ _ ((exacts i j f).mp h)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

