import IU13BMountNearDuoSheetReaderOddCollapse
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

def Undoing (M : ZFCModel.{0}) (A f P j : M.obj) :=
  M.Map j (M.app f P) P ∧
  ∀ x, M.mem x (M.app f P) → M.mem (M.app j x) A ∧ M.app f (M.app j x) = x

structure Spine (M : ZFCModel.{0}) (A f L Ξ : M.obj) : Prop where
  stock : ∃ D, M.Map Ξ M.omega D
  raised : ∀ i, M.mem i M.omega → Elementary M (M.app (M.app f L) i) (M.app L i) (M.app Ξ i)
  lower : ∀ i, M.mem i M.omega → ∀ x, M.mem x (M.app (M.app f L) i) →
    M.mem (M.app (M.app Ξ i) x) A ∧ M.app f (M.app (M.app Ξ i) x) = x
  higher : ∀ i, M.mem i M.omega → ∀ x, M.mem x A → M.mem x (M.app L i) →
    M.app (M.app Ξ i) (M.app f x) = x

include c₁ in
theorem Undoing.actual (pa : M.mem P A) (u : Undoing M A f P j) :
    Elementary M (M.app f P) P j ∧ ∀ x, M.mem x A → M.mem x P → M.app j (M.app f x) = x := by
  obtain ⟨g,el,h,k⟩ := c₁.inverse pa
  have eq : j = g := M.map_ext u.1 el.1 (by
    intro i iw
    have b := u.2 i iw
    have a := k i iw
    exact c₁.cut.injective _ _ b.1 a.1 (b.2.trans a.2.symm))
  exact eq.symm ▸ And.intro el h

include c₁ lm la ya in
theorem Counted.spine (ok : DefaultEmpty M) : ∃ Ξ, Spine M A f L Ξ := by
  have code : CodeWith M (fun s => Undoing M A f (M.app L (s 1)) (s 0)) := by
    unfold Undoing
    playcode ok
  have loc i (iw : M.mem i M.omega) := c₁.value la (c₁.cut.hull.digits _ iw) lm iw
  obtain ⟨D,Ξ,m,w⟩ := choose_internal (P := fun i j => Undoing M A f (M.app L i) j) M.omega code
    (by
      intro i iw
      obtain ⟨g,el,_,k⟩ := c₁.inverse (loc i iw)
      exact ⟨_,el.1,k⟩)
  refine ⟨Ξ,⟨D,m⟩,?_,?_,?_⟩
  · intro i iw
    rw [c₁.nth la ya lm iw]
    exact (Undoing.actual c₁ (loc _ iw) (w i iw)).1
  · intro i iw
    rw [c₁.nth la ya lm iw]
    exact (w i iw).2
  intro i iw
  exact (Undoing.actual c₁ (loc _ iw) (w i iw)).2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

