import IU13BMountNearDuoSheetReaderSnapshotPoint
import IU13BMountNearDuoSheetReaderFormedCode
import IU13BMountNearDuoSheetReaderSavedCode
import IU13BMountNearDuoSheetReaderPastTerms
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
theorem recall_code (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ : M.obj) (n a s : Nat) :
    CodeWith M (fun q => Recall p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂
      (q n) (q a) (q s)) := by
  unfold Recall
  apply CodeWith.every
  apply CodeWith.imp
  · playcode ok
  iterate 3 apply CodeWith.some
  apply CodeWith.both
  · exact saved_code ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G 3 2
  iterate 2
    apply CodeWith.both
    · playcode ok
  apply CodeWith.both
  · apply formed_code ok L B₁ f₂ Z₂ 1 0
    playcode ok
  apply past_terms ok δ C N f₂ Z₂ 2 0 (s+4)
  all_goals playcode ok

theorem state_front_code (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ : M.obj) (x : Nat) :
    CodeWith M (fun q => StateFront p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ (q x)) := by
  unfold StateFront
  iterate 2 apply CodeWith.some
  apply CodeWith.both
  · playcode ok
  apply CodeWith.both
  · apply formed_code ok L B₁ f₂ Z₂ (x+2) 0
    playcode ok
  have c : CodeWith M (fun q => ∃ a, LabelAt M U (q 1) a ∧
      Recall p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ (q 1) a (q 0)) := by
    apply CodeWith.some
    exact (label_at_code ok U 2 0).both (recall_code ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ 2 0 1)
  apply c.congr
  intro q
  constructor
  · rintro ⟨_,⟨S,b,rfl⟩,r⟩
    exact ⟨S,b,r⟩
  rintro ⟨S,b,r⟩
  exact ⟨_,⟨S,b,rfl⟩,r⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


