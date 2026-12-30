import IU13BMountNearDuoSheetReaderSections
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

def Squares (N : ZFCModel.{0}) (R : N.obj) :=
  ∀ X, N.mem X R → ∀ Y, N.mem Y R → ∃ B, N.mem B R ∧
    (∀ z, N.mem z B → ∃ x, N.mem x X ∧ ∃ y, N.mem y Y ∧ z = N.ordered x y) ∧
    (∀ x, N.mem x X → ∀ y, N.mem y Y → N.atPair B x y)

theorem squares_code (R : Nat) :
    Scope.codesIn (fun N _ r => Squares N (r R)) := by
  exact Scope.changeCode (Scope.ciBall R (Scope.ciBall (R+1) (Scope.ciBex (R+2) (Scope.ciAnd (Scope.ciBall 0 (Scope.ciBex 3 (Scope.ciBex 3 (Scope.ciOrdered 2 1 0))))
    (Scope.ciBall 2 (Scope.ciBall 2 (Scope.ciEntry 2 1 0))))))) (fun _ _ _ => Iff.rfl)

theorem squares (inc : Inaccessible M δ) (lev : levels M δ W) : Squares M (M.app W δ) := by
  intro X xx Y yy
  obtain ⟨B,p⟩ := M.cartesian X Y
  refine ⟨B,Rule5.limit_rank_product_object inc lev xx yy p,?_,?_⟩
  · intro z zb
    obtain ⟨x,y,xu,yu,eq⟩ := (p _).mp zb
    exact ⟨x,xu,y,yu,eq⟩
  exact fun x xu y yu => (p _).mpr ⟨x,y,xu,yu,rfl⟩

theorem Squares.products (sq : Squares M R) (xu : M.mem X R) (yu : M.mem Y R) :
    ∃ B, M.mem B R ∧ M.Product X Y B := by
  obtain ⟨B,br,h,k⟩ := sq _ xu _ yu
  refine ⟨B,br,fun z => ⟨?_,?_⟩⟩
  · intro zb
    obtain ⟨x,xx,y,yy,eq⟩ := h _ zb
    exact ⟨x,y,xx,yy,eq⟩
  rintro ⟨x,y,xx,yy,rfl⟩
  exact k _ xx _ yy
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
