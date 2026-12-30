import IU13BMountNearDuoSheetReaderInitialAgree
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
def TapesUnique (M : ZFCModel.{0}) (U Hist Tape : M.obj) :=
  ∀ h, M.mem h Hist → ∀ A, M.mem A U → M.atPair Tape h A →
    ∀ j, M.mem j U → ∀ x, M.mem x U → ∀ y, M.mem y U →
      M.atPair A j x → M.atPair A j y → x = y

theorem tapesUnique_code (Hist Tape : Nat) :
    Scope.codesIn (fun M U r => TapesUnique M U (r Hist) (r Tape)) := by
  exact Scope.changeCode (Scope.ciBall Hist (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Tape+2) 1 0)
    (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciEntry 3 2 1)
    (Scope.ciImp (Scope.ciEntry 3 2 0) (Scope.ciEq 1 0))))))))) (fun _ _ _ => Iff.rfl)

theorem unique_table (p₀ : Policy e₁ Clock νH) (U : M.obj) :
    TapesUnique M U p₀.book.H p₀.book.Tape := by
  intro h hh A _ ta j _ a _ b _ x y
  have m := (p₀.scheme.mount.decode _ hh).1
  rw [map_at p₀.scheme.mount.tape ta] at m
  exact (map_at m x).symm.trans (map_at m y)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
