import IU13BMountNearDuoSheetReaderTuple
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

def TokenMark (N : ZFCModel.{0}) (U Pay Marks u s t : N.obj) :=
  ∃ a, N.mem a U ∧ ∃ c, N.mem c U ∧ ∃ D, N.mem D U ∧
    a = N.ordered s t ∧ N.atPair Marks a c ∧ N.atPair Pay u D ∧ N.mem c D

theorem tokenMark_code (Pay Marks u s t : Nat) :
    Scope.codesIn (fun N U r => TokenMark N U (r Pay) (r Marks) (r u) (r s) (r t)) := by
  exact Scope.changeCode (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 2 (s+3) (t+3))
    (Scope.ciAnd (Scope.ciEntry (Marks+3) 2 1)
    (Scope.ciAnd (Scope.ciEntry (Pay+3) (u+3) 0)
    (Scope.ciMem 1 0))))))) (fun _ _ _ => Iff.rfl)

theorem TokenMark.node (a : TokenMark M Z e₁.payload a₁.marks u s t) : e₁.atoms.node u s t := by
  obtain ⟨_,_,c,_,_,_,rfl,mark,pay,present⟩ := a
  exact (e₁.auth _ _ _).mpr ⟨c,mark,by rwa [map_at e₁.pm pay]⟩

theorem identified {Pay Marks Types : M.obj} (tx : M.isTrans Z)
    (px : M.mem Pay Z) (mx : M.mem Marks Z) (pm : M.Map Pay Types B)
    (ut : M.mem u Types) (a : NativeGstar.ActualPayloadNode M Pay Marks u s t) :
    M.mem s Z ∧ M.mem t Z ∧ TokenMark M Z Pay Marks u s t := by
  obtain ⟨c,mark,present⟩ := a
  obtain ⟨ax,cx⟩ := cell tx mx mark
  have row := (pm.2 _ ut).2
  obtain ⟨sx,ts⟩ := ordered_parts tx ax
  exact ⟨sx,ts,_,ax,c,cx,_,(cell tx px row).2,rfl,mark,row,present⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
