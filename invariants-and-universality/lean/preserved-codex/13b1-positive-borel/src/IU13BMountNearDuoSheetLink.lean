import IU13BMountNearDuoSheetCoimage
import IU13BMountNearDuoSheetCert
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
def Link (N : ZFCModel.{0}) (Codes d ar p z K b R : N.obj) :=
  ∀ v, N.mem v R → ∃ i, N.mem i d ∧ ∃ P, N.sub P Codes ∧
    v = N.ordered i (N.ordered ar P) ∧ N.mem (Plug N p z K v) b

theorem link_code (Codes d ar p z K b R : Nat) :
    Scope.codesIn (fun N _ r => Link N (r Codes) (r d) (r ar) (r p) (r z) (r K) (r b) (r R)) := by
  refine Scope.ciChange (Scope.ciBall R (Scope.ciBex (d+1) (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciSub 1 (Codes+4))
    (Scope.ciAnd (Scope.ciOrdered 3 2 0)
    (Scope.ciAnd (Scope.ciOrdered 0 (ar+4) 1)
    (Scope.ciBex (b+4) (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 3 (p+8) 2)
    (Scope.ciAnd (Scope.ciPair 2 1 1)
    (Scope.ciAnd (Scope.ciOrdered 1 (z+8) 0)
    (Scope.ciOrdered 0 (K+8) 7))))))))))))))) ?_
  intro N U tr r mem
  constructor
  · intro H v hv
    obtain ⟨i,id,P,_,h,_,sub,eq,e,q,qb,m,_,l,_,k,_,a,b₁,c,f⟩ := H v hv
    change v = N.ordered i h at eq
    change h = N.ordered (r ar) P at e
    change q = N.ordered (r p) m at a
    change m = N.pair l l at b₁
    change l = N.ordered (r z) k at c
    change k = N.ordered (r K) v at f
    rw [a,b₁,c,f] at qb
    exact ⟨i,id,P,sub,eq.trans (congrArg (N.ordered i) e),qb⟩
  intro H v hv
  obtain ⟨i,id,P,sub,eq,qb⟩ := H _ hv
  have hx := (ordered_parts tr ((congrArg (fun t => N.mem t U) eq).mp (tr _ (mem R) _ hv))).2
  have mx := (ordered_parts tr (tr _ (mem b) _ qb)).2
  have lx := tr _ mx (N.ordered (r z) (N.ordered (r K) v)) ((N.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact ⟨i,id,P,(ordered_parts tr hx).2,_,hx,sub,eq,rfl,_,qb,_,mx,_,lx,_,(ordered_parts tr lx).2,
    rfl,rfl,rfl,rfl⟩

end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
