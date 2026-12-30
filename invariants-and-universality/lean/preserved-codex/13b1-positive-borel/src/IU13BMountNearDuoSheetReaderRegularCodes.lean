import IU13BMountNearDuoSheetReaderRegularRange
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

theorem regular_code (ok : DefaultEmpty M) {a' : (Nat → M.obj) → M.obj} (p : TermWith M a') :
    CodeWith M (fun q => M.Cofinality (a' q) (a' q)) := by
  apply p.bind (fun _ x => M.Cofinality x x)
  unfold Sets.Cofinality Sets.Card Sets.Equinum Sets.InjOn Sets.Onto
  playcode ok

theorem height_code (ok : DefaultEmpty M) (δ : M.obj) (i j : Nat) :
    CodeWith M (fun q => Ceiling M δ (q i) (q j)) := by
  unfold Ceiling Rising
  repeat' first
    | apply regular_code ok | apply CodeWith.both | apply CodeWith.imp
    | apply CodeWith.some | apply CodeWith.every | apply TermWith.mem
    | apply param_var | apply param_fixed | apply TermWith.app ok
  all_goals playcode ok

theorem first_height_code (ok : DefaultEmpty M) (δ : M.obj) (i j : Nat) :
    CodeWith M (fun q => InitialHeight M δ (q i) (q j)) :=
  (height_code ok δ i j).both (CodeWith.every (CodeWith.imp ((param_var M 0).mem (param_var M (j+1)))
    (height_code ok δ (i+1) 0).neg))

theorem least_height (ok : DefaultEmpty M) (h : Ceiling M δ x k) :
    ∃ v, InitialHeight M δ x v := by
  obtain ⟨A,t⟩ := (height_code ok δ 1 0).cut (M.env x) (M.succ k)
  change ∀ y, M.mem y A ↔ M.mem y (M.succ k) ∧ Ceiling M δ x y at t
  obtain ⟨v,va,min⟩ := M.laws.foundation _ (nonempty_set ((t _).mpr ⟨at_top _ _,h⟩))
  obtain ⟨vk,c⟩ := (t _).mp va
  exact ⟨v,c,fun y yv d => min _ yv ((t _).mpr ⟨(next_ordinal h.1.1.1).1 _ vk _ yv,d⟩)⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
