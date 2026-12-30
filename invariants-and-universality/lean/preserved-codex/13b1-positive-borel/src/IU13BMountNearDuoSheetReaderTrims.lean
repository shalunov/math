import IU13BMountNearDuoSheetReaderRepeat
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

def Trims (N : ZFCModel.{0}) (U Z Ω Types Dom Ar Pay Lang Tower Sat Tree k q p β F δ : N.obj) :=
  ∀ X, N.mem X U → ∀ u, N.mem u Types → ∀ d, N.mem d δ →
    N.atPair Dom u d → N.atPair Ar u p →
    Live N Z Ω Tower Sat Lang Pay Tree k X u β →
    ∃ x, N.mem x Types ∧ N.atPair Dom x d ∧ N.atPair Ar x q ∧
      ∃ B, N.mem B U ∧ ∃ C, N.mem C U ∧ N.atPair Pay u B ∧ N.atPair Pay x C ∧
        RawCut N Ω F q B C

theorem trims_code (Z Ω Types Dom Ar Pay Lang Tower Sat Tree k q p β F δ : Nat) :
    Scope.codesIn (fun N U r => Trims N U (r Z) (r Ω) (r Types) (r Dom) (r Ar) (r Pay) (r Lang) (r Tower) (r Sat) (r Tree) (r k) (r q) (r p) (r β) (r F) (r δ)) := by
  exact Scope.changeCode (Scope.ciAll (Scope.ciBall (Types+1) (Scope.ciBall (δ+2) (Scope.ciImp (Scope.ciEntry (Dom+3) 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+3) 1 (p+3))
    (Scope.ciImp (live_code (Z+3) (Ω+3) (Tower+3) (Sat+3) (Lang+3) (Pay+3) (Tree+3) (k+3) 2 1 (β+3))
    (Scope.ciBex (Types+3) (Scope.ciAnd (Scope.ciEntry (Dom+4) 0 1)
    (Scope.ciAnd (Scope.ciEntry (Ar+4) 0 (q+4))
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (Pay+6) 4 1)
    (Scope.ciAnd (Scope.ciEntry (Pay+6) 2 0)
    (rawCut_code (Ω+6) (F+6) (q+6) 1 0)))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
