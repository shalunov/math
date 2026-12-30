import IU13BMountNearDuoSheetReaderValue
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

def Rule (N : ZFCModel.{0}) (U Zero Ω Bit Types Ar Dom Elastic Root Exc Pay Marks n l k t u s V L W T X : N.obj) :=
  N.mem n Ω ∧ N.mem l Ω ∧ N.mem k Ω ∧ N.Map t k Ω ∧ N.mem u Types ∧
    (∃ i, N.mem i Ω ∧ ∃ j, N.mem j Ω ∧ i = N.succ k ∧ j = N.succ i ∧ N.atPair Ar u j) ∧
    N.mem u Elastic ∧ N.Map X n Bit ∧ N.Map s k Bit ∧
    (∀ i, N.mem i k → N.mem i n ∧ ∃ b, N.mem b Bit ∧ N.atPair s i b ∧ N.atPair X i b) ∧
    (∃ a, N.mem a U ∧ ∃ c, N.mem c U ∧ ∃ D, N.mem D U ∧
      a = N.ordered s t ∧ N.atPair Marks a c ∧ Val N Pay u D ∧ N.mem c D) ∧
    (∃ d, N.mem d U ∧ N.atPair Dom u d ∧
      ((n = Zero ∧ N.mem Bit d) ∨ (n ≠ Zero ∧ ∃ b, N.mem b d ∧ N.atPair Dom V b))) ∧
    ((k = Zero ∧ N.mem u Root) ∨ (k ≠ Zero ∧ N.mem l n ∧
      ∃ i, N.mem i Ω ∧ ∃ a, N.mem a U ∧ ∃ b, N.mem b U ∧
      N.atPair L l i ∧ N.atPair W l a ∧ N.atPair T l b ∧ k = N.succ i ∧
      N.Map a i Ω ∧ (∀ j, N.mem j i → ∃ e, N.mem e Ω ∧ N.atPair a j e ∧ N.atPair t j e) ∧
      N.atPair Exc u b))

theorem rule_code (Zero Ω Bit Types Ar Dom Elastic Root Exc Pay Marks n l k t u s V L W T X : Nat) :
    Scope.codesIn (fun N U r => Rule N U (r Zero) (r Ω) (r Bit) (r Types) (r Ar) (r Dom) (r Elastic) (r Root) (r Exc) (r Pay) (r Marks) (r n) (r l) (r k) (r t) (r u) (r s) (r V) (r L) (r W) (r T) (r X)) := by
  exact Scope.changeCode (Scope.ciAnd (Scope.ciMem n Ω)
    (Scope.ciAnd (Scope.ciMem l Ω)
    (Scope.ciAnd (Scope.ciMem k Ω)
    (Scope.ciAnd (Scope.ciMap t k Ω)
    (Scope.ciAnd (Scope.ciMem u Types)
    (Scope.ciAnd (Scope.ciBex Ω (Scope.ciBex (Ω+1) (Scope.ciAnd (next_code (k+2) 1)
    (Scope.ciAnd (next_code 1 0)
    (Scope.ciEntry (Ar+2) (u+2) 0)))))
    (Scope.ciAnd (Scope.ciMem u Elastic)
    (Scope.ciAnd (Scope.ciMap X n Bit)
    (Scope.ciAnd (Scope.ciMap s k Bit)
    (Scope.ciAnd (Scope.ciBall k (Scope.ciAnd (Scope.ciMem 0 (n+1))
    (Scope.ciBex (Bit+1) (Scope.ciAnd (Scope.ciEntry (s+2) 1 0)
    (Scope.ciEntry (X+2) 1 0)))))
    (Scope.ciAnd (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 2 (s+3) (t+3))
    (Scope.ciAnd (Scope.ciEntry (Marks+3) 2 1)
    (Scope.ciAnd (val_code (Pay+3) (u+3) 0)
    (Scope.ciMem 1 0)))))))
    (Scope.ciAnd (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (Dom+1) (u+1) 0)
    (Scope.ciOr (Scope.ciAnd (Scope.ciEq (n+1) (Zero+1))
    (Scope.ciMem (Bit+1) 0))
    (Scope.ciAnd (Scope.ciNot (Scope.ciEq (n+1) (Zero+1)))
    (Scope.ciBex 0 (Scope.ciEntry (Dom+2) (V+2) 0))))))
    (Scope.ciOr (Scope.ciAnd (Scope.ciEq k Zero)
    (Scope.ciMem u Root))
    (Scope.ciAnd (Scope.ciNot (Scope.ciEq k Zero))
    (Scope.ciAnd (Scope.ciMem l n)
    (Scope.ciBex Ω (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (L+3) (l+3) 2)
    (Scope.ciAnd (Scope.ciEntry (W+3) (l+3) 1)
    (Scope.ciAnd (Scope.ciEntry (T+3) (l+3) 0)
    (Scope.ciAnd (next_code 2 (k+3))
    (Scope.ciAnd (Scope.ciMap 1 2 (Ω+3))
    (Scope.ciAnd (Scope.ciBall 2 (Scope.ciBex (Ω+4) (Scope.ciAnd (Scope.ciEntry 3 1 0)
    (Scope.ciEntry (t+5) 1 0))))
    (Scope.ciEntry (Exc+3) (u+3) 0))))))))))))))))))))))))) (fun _ _ _ => Iff.rfl)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
