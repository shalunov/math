import IU13BMountNearDuoSheetReaderSource
import IU13BMountNearDuoSheetReaderTarget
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

def Script (N : ZFCModel.{0}) (U Zero One Ω Bit Types Ar Dom Elastic Root Exc Pay Marks Len Prev Lens Words Subs Inputs Hist I E First Score : N.obj) :=
  ∀ h, N.mem h Hist → ∀ a, N.mem a I → a = N.ordered Zero h →
    ∃ n, N.mem n Ω ∧ ∃ l, N.mem l Ω ∧ ∃ k, N.mem k Ω ∧ ∃ u, N.mem u E ∧
    ∃ t, N.mem t U ∧ ∃ s, N.mem s U ∧ ∃ V, N.mem V U ∧ ∃ L, N.mem L U ∧
    ∃ W, N.mem W U ∧ ∃ T, N.mem T U ∧ ∃ X, N.mem X U ∧ ∃ m, N.mem m I ∧
    ∃ p, N.mem p U ∧ ∃ q, N.mem q U ∧ ∃ r₀, N.mem r₀ U ∧ ∃ i, N.mem i U ∧ ∃ j, N.mem j U ∧
    p = N.ordered t u ∧ q = N.ordered l p ∧ r₀ = N.ordered h q ∧ m = N.ordered One r₀ ∧
    Val N First a m ∧ Val N Score m i ∧ Val N Score a j ∧ N.mem i j ∧ Val N Len h n ∧
    Val N Prev h V ∧ Val N Lens h L ∧ Val N Words h W ∧ Val N Subs h T ∧ Val N Inputs h X ∧
    Rule N U Zero Ω Bit Types Ar Dom Elastic Root Exc Pay Marks n l k t u s V L W T X

theorem script_code (Zero One Ω Bit Types Ar Dom Elastic Root Exc Pay Marks Len Prev Lens Words Subs Inputs Hist I E First Score : Nat) :
    Scope.codesIn (fun N U r => Script N U (r Zero) (r One) (r Ω) (r Bit) (r Types) (r Ar) (r Dom) (r Elastic) (r Root) (r Exc) (r Pay) (r Marks) (r Len) (r Prev) (r Lens) (r Words) (r Subs) (r Inputs) (r Hist) (r I) (r E) (r First) (r Score)) := by
  exact Scope.changeCode (Scope.ciBall Hist (Scope.ciBall (I+1) (Scope.ciImp (Scope.ciOrdered 0 (Zero+2) 1)
    (Scope.ciBex (Ω+2) (Scope.ciBex (Ω+3) (Scope.ciBex (Ω+4) (Scope.ciBex (E+5) (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciBex (I+13) (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 4 12 13)
    (Scope.ciAnd (Scope.ciOrdered 3 15 4)
    (Scope.ciAnd (Scope.ciOrdered 2 18 3)
    (Scope.ciAnd (Scope.ciOrdered 5 (One+19) 2)
    (Scope.ciAnd (val_code (First+19) 17 5)
    (Scope.ciAnd (val_code (Score+19) 5 1)
    (Scope.ciAnd (val_code (Score+19) 17 0)
    (Scope.ciAnd (Scope.ciMem 1 0)
    (Scope.ciAnd (val_code (Len+19) 18 16)
    (Scope.ciAnd (val_code (Prev+19) 18 10)
    (Scope.ciAnd (val_code (Lens+19) 18 9)
    (Scope.ciAnd (val_code (Words+19) 18 8)
    (Scope.ciAnd (val_code (Subs+19) 18 7)
    (Scope.ciAnd (val_code (Inputs+19) 18 6)
    (rule_code (Zero+19) (Ω+19) (Bit+19) (Types+19) (Ar+19) (Dom+19) (Elastic+19) (Root+19) (Exc+19) (Pay+19) (Marks+19) 16 15 14 12 13 11 10 9 8 7 6))))))))))))))))))))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
