import IU13BMountNearDuoSheetReaderHullRows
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

def Fibre (M : ZFCModel.{0}) (n P s t i : M.obj) :=
  M.Map s n P ∧ M.Map t n P ∧
    ∀ j, M.mem j n → j ≠ i → ∀ x, M.atPair s j x → M.atPair t j x

theorem fibre_iff : Fibre M n P s t i ↔ column M n P s t i := by
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨u,v,fun j jn ne => (map_at v (h j jn ne _ (u.2 _ jn).2)).symm⟩
  rintro ⟨u,v,h⟩
  refine ⟨u,v,?_⟩
  intro j jn ne x sx
  rw [←map_at u sx,h j jn ne]
  exact (v.2 _ jn).2

theorem hull_project (M : ZFCModel.{0}) : HullLaw M (Output M (Large.project M)) := by
  let B (n P D i E : M.obj) := ∀ s, M.mem s E ↔ ∃ t, M.mem t D ∧ Fibre M n P s t i
  have d : M.D (fun s => B (s 1) (s 2) (s 3) (s 4) (s 0)) := by
    unfold B Fibre
    sets16410
  apply (output_rule d (P := B) (fun _ _ _ _ _ _ a b =>
    M.laws.ext _ _ (fun z => (a z).trans (b z).symm))).change
  intro A _ rule n P D i na pa da ia x h
  apply rule _ _ _ _ na pa da ia
  simpa only [B, fibre_iff, Large.project] using h

theorem hull_fibre (M : ZFCModel.{0}) :
    HullLaw M (fun A => ∀ n P E i s, M.mem n A → M.mem P A → M.mem E A →
      M.mem i A → M.mem s A → M.mem i n →
      (∃ t, M.mem t E ∧ column M n P s t i) →
      ∃ t, M.mem t E ∧ column M n P s t i ∧ M.mem (M.app t i) A) := by
  let B (n P E i s x : M.obj) := ∃ t, M.mem t E ∧ Fibre M n P s t i ∧ M.atPair t i x
  have d : M.D (fun v => B (v 1) (v 2) (v 3) (v 4) (v 5) (v 0)) := by
    unfold B Fibre
    sets16410
  apply (table_rule d (P := B)).change
  intro A _ rule n P E i s na pa ea ia sa hi test
  obtain ⟨t,te,c⟩ := test
  obtain ⟨x,xa,u,ue,col,pair⟩ := rule _ _ _ _ _ na pa ea ia sa
    ⟨_,t,te,fibre_iff.mpr c,(c.2.1.2 _ hi).2⟩
  exact ⟨_,ue,fibre_iff.mp col,(map_at col.2.1 pair).symm ▸ xa⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
