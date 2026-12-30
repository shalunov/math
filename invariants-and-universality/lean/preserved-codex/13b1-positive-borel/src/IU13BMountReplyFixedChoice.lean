import IU13BMountReplyPick
import IU13BMountReplyTables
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

theorem Pick.small (sel : Pick M Clock n flag y') : M.mem flag M.two ∧ M.mem y' M.two := by
  obtain ⟨_,_,⟨_,rfl,b⟩|⟨_,rfl,rfl⟩⟩ := sel
  · exact ⟨below_top (at_top _ _),b⟩
  exact ⟨at_top _ _,below_top (at_top _ _)⟩

theorem fixed_choice (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (turn : Turn p₀ h₀ r₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (sel : Pick M Clock r₁.n flag y') :
    M.app f' (M.succ r₁.n) = M.succ r₁.n ∧ M.app f' flag = flag ∧ M.app f' y' = y' := by
  obtain ⟨_,reg⟩ := stage.held.original.region cf dt ad
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  exact ⟨stage.held.natural reg (M.laws.infinity.1.2 _ turn.legal.1),
    stage.held.natural reg (M.omega_ord.1 _ tw _ sel.small.1),
    stage.held.natural reg (M.omega_ord.1 _ tw _ sel.small.2)⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
