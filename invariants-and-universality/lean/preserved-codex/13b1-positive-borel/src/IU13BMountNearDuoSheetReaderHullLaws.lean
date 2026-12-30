import IU13BMountNearDuoSheetReaderLiftRoot
import IU13BMountNearDuoSheetReaderEvenDrop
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

def HullLaw (M : ZFCModel.{0}) (φ : M.obj → Prop) :=
  ∃ l, ∀ A, Honest M l A → M.sub M.omega A → φ A

theorem HullLaw.combine (a : HullLaw M φ) (b : HullLaw M ψ) :
    HullLaw M (fun A => φ A ∧ ψ A) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨m,g⟩ := b
  exact ⟨l ++ m,fun A d w =>
    ⟨h A (fun _ i => d _ (List.mem_append_left _ i)) w,
      g A (fun _ i => d _ (List.mem_append_right _ i)) w⟩⟩

theorem HullLaw.change (a : HullLaw M φ) (b : ∀ A, M.sub M.omega A → φ A → ψ A) :
    HullLaw M ψ := by
  obtain ⟨l,h⟩ := a
  exact ⟨l,fun A d w => b A w (h A d w)⟩

def Retain (M : ZFCModel.{0}) (P : (Nat → M.obj) → Prop) (A : M.obj) :=
  ∀ v, (∀ i, M.mem (v i) A) → (∃ x, P (push x v)) → ∃ x, M.mem x A ∧ P (push x v)

theorem retain {P : (Nat → M.obj) → Prop} (a : M.D P) : HullLaw M (Retain M P) := by
  obtain ⟨u,h⟩ := a
  refine ⟨[.all (.imp u .bot),u],?_⟩
  intro A d _ v inside some
  by_contra bad
  have neg : IU13B2.Dyadic.Fragment.Sat M A v (.all (.imp u .bot)) := by
    intro x xa sat
    have r : ∀ i, M.mem (push x v i) A := by
      rintro (_|n)
      · exact xa
      exact inside _
    exact bad ⟨x,xa,(h _).mp ((d u (by simp) _ r).mp sat)⟩
  obtain ⟨x,xp⟩ := some
  exact (d _ (by exact List.mem_cons_self) _ inside).mp neg x ((h _).mpr xp)

theorem room_push (x₀ : M.mem x A) (h : ∀ i, M.mem (env i) A) :
    ∀ i, M.mem (push x env i) A := by
  rintro (_|i)
  · exact x₀
  exact h _
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

