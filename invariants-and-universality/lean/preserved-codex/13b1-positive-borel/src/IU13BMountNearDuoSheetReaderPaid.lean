import IU13BMountNearDuoSheetReaderCrossCut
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
def Paid (N : ZFCModel.{0}) (c z K v y : N.obj) := N.mem (Plug N c z K v) y

theorem paid_code (c z K v y : Nat) :
    Scope.codesIn (fun N _ r => Paid N (r c) (r z) (r K) (r v) (r y)) := by
  refine Scope.ciChange (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome
    (Scope.ciAnd (Scope.ciOrdered 3 (K+4) (v+4)) (Scope.ciAnd (Scope.ciOrdered 2 (z+4) 3)
      (Scope.ciAnd (Scope.ciPair 1 2 2) (Scope.ciAnd (Scope.ciOrdered 0 (c+4) 1)
        (Scope.ciMem 0 (y+4)))))))))) ?_
  intro N U tr r mem
  constructor
  · rintro ⟨a,_,b,_,d,_,e,_,links⟩
    change a = N.ordered (r K) (r v) ∧ b = N.ordered (r z) a ∧ d = N.pair b b ∧
      e = N.ordered (r c) d ∧ N.mem e (r y) at links
    obtain ⟨rfl,rfl,rfl,rfl,entry⟩ := links
    exact entry
  intro entry
  have pk := tr _ (mem y) _ entry
  have dt := (ordered_parts tr pk).2
  have dt' := tr _ dt _ ((N.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact ⟨_,(ordered_parts tr dt').2,_,dt',_,dt,_,pk,rfl,rfl,rfl,rfl,entry⟩

theorem column_code (T c z K y R : Nat) :
    Scope.codesIn (fun N _ r => Column N (r T) (r c) (r z) (r K) (r y) (r R)) := by
  refine Scope.ciChange (Scope.ciAnd (Scope.ciSub R T) (Scope.ciBall T
    (Scope.ciIff (Scope.ciMem 0 (R+1)) (paid_code (c+1) (z+1) (K+1) 0 (y+1))))) ?_
  intro N U tr r mem
  change (N.sub (r R) (r T) ∧ ∀ v, N.mem v (r T) →
    (N.mem v (r R) ↔ Paid N (r c) (r z) (r K) v (r y))) ↔ _
  constructor
  · rintro ⟨sub,iff⟩ v
    exact ⟨fun rv => ⟨sub _ rv,(iff v (sub _ rv)).mp rv⟩,fun h => (iff v h.1).mpr h.2⟩
  intro col
  exact ⟨fun v rv => ((col v).mp rv).1,fun v tv => ⟨fun rv => ((col v).mp rv).2,
    fun p => (col v).mpr ⟨tv,p⟩⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
