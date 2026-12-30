import IU13BMountNearDuoSheetReaderTuneMem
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
def Probe (N : ZFCModel.{0}) (z o K c τ S g : N.obj) :=
  N.atPair S (N.ordered c (TwinKey.pair N z o K τ)) g

theorem probe_code (z o K c τ S g : Nat) :
    Scope.codesIn (fun N _ r => Probe N (r z) (r o) (r K) (r c) (r τ) (r S) (r g)) := by
  refine Scope.ciChange (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome
    (Scope.ciAnd (Scope.ciOrdered 3 (z+4) (τ+4)) (Scope.ciAnd (Scope.ciOrdered 2 (o+4) (K+4))
      (Scope.ciAnd (Scope.ciPair 1 3 2) (Scope.ciAnd (Scope.ciOrdered 0 (c+4) 1)
        (Scope.ciEntry (S+4) 0 (g+4)))))))))) ?_
  intro N U tr r mem
  constructor
  · rintro ⟨a,_,b,_,d,_,e,_,links⟩
    change a = N.ordered (r z) (r τ) ∧ b = N.ordered (r o) (r K) ∧ d = N.pair a b ∧
      e = N.ordered (r c) d ∧ N.atPair (r S) e (r g) at links
    obtain ⟨rfl,rfl,rfl,rfl,entry⟩ := links
    exact entry
  intro entry
  have pk := (cell tr (mem S) entry).1
  have dt := (ordered_parts tr pk).2
  exact ⟨_,tr _ dt _ ((N.laws.pair_spec _ _ _).mpr (.inl rfl)),
    _,tr _ dt _ ((N.laws.pair_spec _ _ _).mpr (.inr rfl)),_,dt,_,pk,rfl,rfl,rfl,rfl,entry⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
