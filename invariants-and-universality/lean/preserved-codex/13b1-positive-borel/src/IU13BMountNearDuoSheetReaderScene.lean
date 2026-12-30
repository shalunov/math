import IU13BMountNearDuoSheetReaderSite
import IU13BMountNearDuoSheetReaderTest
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

def Scene (N : ZFCModel.{0}) (U Zero Ω δ Rank Sats Lang Pay w u p q k s t : N.obj) :=
  ∃ b, N.mem b U ∧ ∃ i, N.mem i U ∧ ∃ j, N.mem j U ∧ ∃ l, N.mem l U ∧
  ∃ V, N.mem V U ∧ ∃ L, N.mem L U ∧ ∃ a, N.mem a U ∧ ∃ π, N.mem π U ∧
  ∃ f, N.mem f U ∧ ∃ h, N.mem h U ∧
    N.mem δ b ∧ i = N.succ b ∧ j = N.succ i ∧ l = N.succ j ∧ N.sub p q ∧
    Tested N U Ω Rank Sats Lang Pay w l f V ∧ Tested N U Ω Rank Sats Lang Pay u i h L ∧
    Spell N p q L h a π f ∧ Site N U Zero L k s t b f h

theorem scene_code (Zero Ω δ Rank Sats Lang Pay w u p q k s t : Nat) :
    Scope.codesIn (fun N U r => Scene N U (r Zero) (r Ω) (r δ) (r Rank) (r Sats) (r Lang) (r Pay) (r w) (r u) (r p) (r q) (r k) (r s) (r t)) := by
  exact Scope.changeCode (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciMem (δ+10) 9)
    (Scope.ciAnd (next_code 9 8)
    (Scope.ciAnd (next_code 8 7)
    (Scope.ciAnd (next_code 7 6)
    (Scope.ciAnd (Scope.ciSub (p+10) (q+10))
    (Scope.ciAnd (tested_code (Ω+10) (Rank+10) (Sats+10) (Lang+10) (Pay+10) (w+10) 6 1 5)
    (Scope.ciAnd (tested_code (Ω+10) (Rank+10) (Sats+10) (Lang+10) (Pay+10) (u+10) 8 0 4)
    (Scope.ciAnd (spell_code (p+10) (q+10) 4 0 3 2 1)
    (site_code (Zero+10) 4 (k+10) (s+10) (t+10) 9 1 0))))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
