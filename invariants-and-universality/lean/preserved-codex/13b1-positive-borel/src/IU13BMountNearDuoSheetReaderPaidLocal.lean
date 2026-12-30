import IU13BMountNearDuoSheetReaderRefill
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

def Plugged (N : ZFCModel.{0}) (p z K v b : N.obj) :=
  N.mem (Plug N p z K v) b

theorem plugged_code (p z K v b : Nat) :
    Scope.codesIn (fun N _ r => Plugged N (r p) (r z) (r K) (r v) (r b)) := by
  refine Scope.ciChange (Scope.ciBex b (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 3 (p+4) 2)
    (Scope.ciAnd (Scope.ciPair 2 1 1)
    (Scope.ciAnd (Scope.ciOrdered 1 (z+4) 0)
    (Scope.ciOrdered 0 (K+4) (v+4))))))))) ?_
  intro N U tr r mem
  constructor
  · rintro ⟨q,qb,m,_,l,_,k,_,a,b₁,c,d⟩
    change q = N.ordered (r p) m at a
    change m = N.pair l l at b₁
    change l = N.ordered (r z) k at c
    change k = N.ordered (r K) (r v) at d
    rw [a,b₁,c,d] at qb
    exact qb
  intro qb
  have mx := (ordered_parts tr (tr _ (mem b) _ qb)).2
  have lx := tr _ mx (N.ordered (r z) (N.ordered (r K) (r v))) ((N.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact ⟨_,qb,_,mx,_,lx,_,(ordered_parts tr lx).2,rfl,rfl,rfl,rfl⟩

theorem paid_under (tr : M.isTrans L) (h : M.mem (Plug M p z K v) L) :
    M.mem v L := by
  have mx := (ordered_parts tr h).2
  have lx := tr _ mx (M.ordered z (M.ordered K v)) ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact (ordered_parts tr (ordered_parts tr lx).2).2
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
