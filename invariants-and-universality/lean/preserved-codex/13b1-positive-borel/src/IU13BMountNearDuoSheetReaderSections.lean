import IU13BMountNearDuoSheetReaderRelativeAbove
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

def SectionTable (N : ZFCModel.{0}) (U X Y j D A E : N.obj) :=
  ∃ I, N.mem I U ∧ ∃ J, N.mem J U ∧
    (∀ x, N.mem x U → (N.mem x I ↔ N.mem x X ∧ N.sub x D)) ∧
    (∀ y, N.mem y U → (N.mem y J ↔ N.sub y A)) ∧
    N.Map E I J ∧
    ∀ x, N.mem x I → ∀ y, N.mem y J → N.atPair E x y →
      ∀ s, N.mem s Y → N.atPair j x s → ∀ i, N.mem i A → (N.mem i y ↔ N.mem i s)

theorem sectionTable_code (X Y j D A E : Nat) :
    Scope.codesIn (fun N U r => SectionTable N U (r X) (r Y) (r j) (r D) (r A) (r E)) := by
  exact Scope.changeCode (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciAll (Scope.ciIff (Scope.ciMem 0 2)
    (Scope.ciAnd (Scope.ciMem 0 (X+3))
    (Scope.ciSub 0 (D+3)))))
    (Scope.ciAnd (Scope.ciAll (Scope.ciIff (Scope.ciMem 0 1)
    (Scope.ciSub 0 (A+3))))
    (Scope.ciAnd (Scope.ciMap (E+2) 1 0)
    (Scope.ciBall 1 (Scope.ciBall 1 (Scope.ciImp (Scope.ciEntry (E+4) 1 0)
    (Scope.ciBall (Y+4) (Scope.ciImp (Scope.ciEntry (j+5) 2 0)
    (Scope.ciBall (A+5) (Scope.ciIff (Scope.ciMem 0 2)
    (Scope.ciMem 0 1))))))))))))) (fun _ _ _ => Iff.rfl)

def SectionTables (N : ZFCModel.{0}) (U R : N.obj) :=
  ∀ X, N.mem X R → ∀ Y, N.mem Y U → ∀ j, N.mem j U → N.Map j X Y →
    ∀ D, N.mem D R → ∀ A, N.mem A R → ∃ E, N.mem E R ∧ SectionTable N U X Y j D A E

theorem sectionTables_code (R : Nat) :
    Scope.codesIn (fun N U r => SectionTables N U (r R)) := by
  exact Scope.changeCode (Scope.ciBall R (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciMap 0 2 1)
    (Scope.ciBall (R+3) (Scope.ciBall (R+4) (Scope.ciBex (R+5) (sectionTable_code 5 4 3 2 1 0)))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
