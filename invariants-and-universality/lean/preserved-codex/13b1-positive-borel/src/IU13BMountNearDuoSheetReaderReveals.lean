import IU13BMountNearDuoSheetReaderMark
import IU13BMountNearDuoSheetReaderEnact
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

def Reveals (N : ZFCModel.{0}) (U Zero Ω Bit δ Rank Sats Lang Pay Marks Types Ar Hi Cap Exc Accept : N.obj) :=
  ∀ u, N.mem u Accept → N.mem u Types → ∀ w, N.mem w Types →
  ∀ p, N.mem p Ω → ∀ a, N.mem a Ω → a = N.succ p → N.atPair Ar w a →
  N.atPair Hi w p → N.atPair Cap w p → TokenMark N U Pay Marks w Zero Zero →
  N.atPair Exc u w → ∀ k, N.mem k Ω → ∀ i, N.mem i Ω → ∀ q, N.mem q Ω →
  i = N.succ k → q = N.succ i → N.atPair Ar u q →
  ∀ s, N.mem s U → ∀ t, N.mem t U → N.Map s k Bit → N.Map t k Ω →
  TokenMark N U Pay Marks u s t → Scene N U Zero Ω δ Rank Sats Lang Pay w u a q k s t

theorem reveals_code (Zero Ω Bit δ Rank Sats Lang Pay Marks Types Ar Hi Cap Exc Accept : Nat) :
    Scope.codesIn (fun N U r => Reveals N U (r Zero) (r Ω) (r Bit) (r δ) (r Rank) (r Sats) (r Lang) (r Pay) (r Marks) (r Types) (r Ar) (r Hi) (r Cap) (r Exc) (r Accept)) := by
  exact Scope.changeCode (Scope.ciBall Accept (Scope.ciImp (Scope.ciMem 0 (Types+1))
    (Scope.ciBall (Types+1) (Scope.ciBall (Ω+2) (Scope.ciBall (Ω+3) (Scope.ciImp (next_code 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+4) 2 0)
    (Scope.ciImp (Scope.ciEntry (Hi+4) 2 1)
    (Scope.ciImp (Scope.ciEntry (Cap+4) 2 1)
    (Scope.ciImp (tokenMark_code (Pay+4) (Marks+4) 2 (Zero+4) (Zero+4))
    (Scope.ciImp (Scope.ciEntry (Exc+4) 3 2)
    (Scope.ciBall (Ω+4) (Scope.ciBall (Ω+5) (Scope.ciBall (Ω+6) (Scope.ciImp (next_code 2 1)
    (Scope.ciImp (next_code 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+7) 6 0)
    (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciMap 1 4 (Bit+9))
    (Scope.ciImp (Scope.ciMap 0 4 (Ω+9))
    (Scope.ciImp (tokenMark_code (Pay+9) (Marks+9) 8 1 0)
    (scene_code (Zero+9) (Ω+9) (δ+9) (Rank+9) (Sats+9) (Lang+9) (Pay+9) 7 8 5 2 4 1 0))))))))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
