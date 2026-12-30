import IU13BMountNearDuoSheetReaderFactorTrace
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
def SquareBank (M : ZFCModel.{0}) (U d A : M.obj) :=
  ∀ y, M.mem y U →
    (∀ x, M.mem x y → ∃ i, M.mem i d ∧ ∃ j, M.mem j d ∧ x = M.ordered i j) →
    M.mem y A

theorem squareBank_code (d A : Nat) :
    Scope.codesIn (fun N U r => SquareBank N U (r d) (r A)) := by
  exact Scope.changeCode (Scope.ciAll (Scope.ciImp
    (Scope.ciBall 0 (Scope.ciBex (d+2) (Scope.ciBex (d+3) (Scope.ciOrdered 2 1 0))))
    (Scope.ciMem 0 (A+1)))) (fun _ _ _ => Iff.rfl)

theorem square_bank (large : Shelters M X β C) (dc : M.mem d C) :
    ∃ A, M.mem A C ∧ SquareBank M X d A := by
  obtain ⟨I,ic,prod⟩ := large.2.2.1.products dc dc
  obtain ⟨A,ac,law⟩ := large.2.2.2.2 _ ic
  refine ⟨A,ac,?_⟩
  intro y yx sm
  apply (law _ yx).mpr
  intro x xy
  obtain ⟨i,id,j,jd,eq⟩ := sm _ xy
  exact (prod x).mpr ⟨i,j,id,jd,eq⟩

theorem square_bank_image (arrow : Elementary M X Z g) (tx : M.isTrans X) (tz : M.isTrans Z)
    (dx : M.mem d X) (ax : M.mem A X) (old : SquareBank M X d A) :
    SquareBank M Z (M.app g d) (M.app g A) :=
  (transport_local (squareBank_code 0 1) arrow tx tz 1 (push d (fun _ => A)) ax
    (fun i _ => push_read dx (fun _ => ax) i)).mp old
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
