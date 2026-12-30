import IU13BMountNearDuoSheetReaderOddWord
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

def RowGrowth (M : ZFCModel.{0}) (W i j f : M.obj) :=
  ∀ s t u a b c,
    M.app W i = M.ordered (M.ordered s t) u →
    M.app W j = M.ordered (M.ordered a b) c →
    M.sub (M.app f t) b ∧ ¬M.sub b (M.app f t) ∧ M.sub (M.app f u) c

theorem grow_rows (p₁ : M.app W i = M.ordered (M.ordered s t) u)
    (p₂ : M.app W j = M.ordered (M.ordered a b) c)
    (words : M.sub (M.app f t) b ∧ ¬M.sub b (M.app f t)) (labels : M.sub (M.app f u) c) :
    RowGrowth M W i j f := by
  intro _ _ _ _ _ _ h k
  obtain ⟨r,rfl⟩ := ordered_inj (M := M) (p₁.symm.trans h)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) r
  obtain ⟨q,rfl⟩ := ordered_inj (M := M) (p₂.symm.trans k)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q
  exact ⟨words.1,words.2,labels⟩

def RowGrowthAt (M : ZFCModel.{0}) (L O J I W j : M.obj) :=
  ∀ i f, Line M L O J i j f → M.mem i I → i = j ∨ RowGrowth M W i j f

theorem growth_code (ok : DefaultEmpty M) (L O J I W : M.obj) :
    CodeWith M (fun v => RowGrowthAt M L O J I W (v 0)) := by
  unfold RowGrowthAt RowGrowth
  iterate 2 apply CodeWith.every
  apply CodeWith.imp (code_line ok L O J 1 2 0)
  playcode ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
