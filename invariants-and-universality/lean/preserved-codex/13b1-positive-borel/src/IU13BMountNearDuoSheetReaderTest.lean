import IU13BMountNearDuoSheetReaderTuple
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

def Tested (N : ZFCModel.{0}) (Space Ω Rank Sats Lang Pay u η g Ht : N.obj) :=
  ∃ S, N.mem S Space ∧ ∃ C, N.mem C Space ∧ ∃ B, N.mem B Space ∧
    Val N Rank η Ht ∧ Val N Sats η S ∧ Val N Lang u C ∧ Val N Pay u B ∧
    N.Map g Ω Ht ∧ Loom.typeTruth N C S g B

theorem tested_code (Ω Rank Sats Lang Pay u η g Ht : Nat) :
    Scope.codesIn (fun N Space r => Tested N Space (r Ω) (r Rank) (r Sats) (r Lang) (r Pay) (r u) (r η) (r g) (r Ht)) := by
  exact Scope.changeCode (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (val_code (Rank+3) (η+3) (Ht+3))
    (Scope.ciAnd (val_code (Sats+3) (η+3) 2)
    (Scope.ciAnd (val_code (Lang+3) (u+3) 1)
    (Scope.ciAnd (val_code (Pay+3) (u+3) 0)
    (Scope.ciAnd (Scope.ciMap (g+3) (Ω+3) (Ht+3))
    (truth_code 1 2 (g+3) 0))))))))) (fun _ _ _ => Iff.rfl)

theorem test_source (tx : M.isTrans Z) (sx : M.mem a₁.sats Z) (lx : M.mem e₁.lang Z)
    (px : M.mem e₁.payload Z) (ut : M.mem u e₁.atoms.types)
    (hi : M.mem η (M.succ θ)) (hm : M.Map h M.omega (M.app Tower η))
    (truth : Loom.typeTruth M (M.app e₁.lang u) (M.app a₁.sats η) h (M.app e₁.payload u)) :
    Tested M Z M.omega Tower a₁.sats e₁.lang e₁.payload u η h (M.app Tower η) := by
  have sv := val_at a₁.satMap hi
  have lv := val_at e₁.lm ut
  have pv := val_at e₁.pm ut
  exact ⟨_,(cell tx sx sv.1).2,_,(cell tx lx lv.1).2,_,(cell tx px pv.1).2,
    val_at a₁.lev.1.choose_spec hi,sv,lv,pv,hm,truth⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
