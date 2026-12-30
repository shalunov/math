import IU13BMountNearDuoSheetReaderHullLaws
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

theorem table_rule {P : M.obj → M.obj → M.obj → M.obj → M.obj → M.obj → Prop}
    (tst : M.D (fun v => P (v 1) (v 2) (v 3) (v 4) (v 5) (v 0))) :
    HullLaw M (fun A => ∀ a b c d e, M.mem a A → M.mem b A → M.mem c A →
      M.mem d A → M.mem e A → (∃ x, P a b c d e x) → ∃ x, M.mem x A ∧ P a b c d e x) := by
  apply (retain tst).change
  intro A _ law a b c d e ha hb hc hd he test
  exact law (push a (push b (push c (push d (M.env e)))))
    (room_push ha (room_push hb (room_push hc (room_push hd (fun _ => he))))) test

def Output (M : ZFCModel.{0}) (P : M.obj → M.obj → M.obj → M.obj → M.obj → Prop)
    (A : M.obj) :=
  ∀ a b c d, M.mem a A → M.mem b A → M.mem c A → M.mem d A →
    ∀ x, P a b c d x → M.mem x A

theorem output_rule {P : M.obj → M.obj → M.obj → M.obj → M.obj → Prop}
    (tst : M.D (fun v => P (v 1) (v 2) (v 3) (v 4) (v 0)))
    (unique : ∀ a b c d x y, P a b c d x → P a b c d y → x = y) :
    HullLaw M (Output M P) := by
  apply (table_rule (P := fun a b c d _ => P a b c d) tst).change
  intro A _ law a b c d ha hb hc hd x test
  obtain ⟨y,hy,p⟩ := law a b c d d ha hb hc hd hd ⟨x,test⟩
  rwa [unique _ _ _ _ x y test p]

theorem hull_adjoin (M : ZFCModel.{0}) :
    HullLaw M (fun A => ∀ x y, M.mem x A → M.mem y A → M.mem (M.adjoin x y) A) := by
  let P (x y _ _ t : M.obj) := ∀ z, M.mem z t ↔ M.mem z x ∨ z = y
  have d : M.D (fun v => P (v 1) (v 2) (v 3) (v 4) (v 0)) := by
    unfold P
    sets16410
  apply (output_rule d (P := P) (fun _ _ _ _ _ _ a b =>
    M.laws.ext _ _ (fun z => (a z).trans (b z).symm))).change
  intro A _ rule x y hx hy
  exact rule _ _ _ _ hx hy hx hy _ (fun z => M.adjoin_iff x y z)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

