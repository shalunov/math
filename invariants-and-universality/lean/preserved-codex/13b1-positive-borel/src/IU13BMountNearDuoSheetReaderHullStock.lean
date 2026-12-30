import IU13BMountNearDuoSheetReaderHullTest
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

theorem hull_codes (M : ZFCModel.{0}) :
    HullLaw M (fun A => ∀ n P V, M.mem n A → M.mem P A → codes M n P V → M.mem V A) := by
  let B (n P _ _ V : M.obj) := codes M n P V
  have d : M.D (fun s => B (s 1) (s 2) (s 3) (s 4) (s 0)) := by
    unfold B codes
    sets16410
  apply (output_rule d (P := B) (fun _ _ _ _ _ _ a b =>
    M.laws.ext _ _ (fun z => (a z).trans (b z).symm))).change
  exact fun _ _ rule _ _ _ i j c => rule _ _ _ _ i j i j _ c

theorem hull_minus (M : ZFCModel.{0}) :
    HullLaw M (fun A => ∀ V D F, M.mem V A → M.mem D A → minus M V D F → M.mem F A) := by
  let B (V D _ _ F : M.obj) := minus M V D F
  have d : M.D (fun s => B (s 1) (s 2) (s 3) (s 4) (s 0)) := by
    unfold B minus
    sets16410
  apply (output_rule d (P := B) (fun _ _ _ _ _ _ a b =>
    M.laws.ext _ _ (fun z => (a z).trans (b z).symm))).change
  exact fun _ _ rule _ _ _ i j c => rule _ _ _ _ i j i j _ c

theorem hull_meet (M : ZFCModel.{0}) :
    HullLaw M (fun A => ∀ V D F, M.mem V A → M.mem D A → meet M V D F → M.mem F A) := by
  let B (V D _ _ F : M.obj) := meet M V D F
  have d : M.D (fun s => B (s 1) (s 2) (s 3) (s 4) (s 0)) := by
    unfold B meet
    sets16410
  apply (output_rule d (P := B) (fun _ _ _ _ _ _ a b =>
    M.laws.ext _ _ (fun z => (a z).trans (b z).symm))).change
  exact fun _ _ rule _ _ _ i j c => rule _ _ _ _ i j i j _ c
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

