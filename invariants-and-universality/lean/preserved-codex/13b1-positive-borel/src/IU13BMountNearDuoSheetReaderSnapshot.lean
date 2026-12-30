import IU13BMountNearDuoSheetReaderCausal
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

structure Snapshot (M : ZFCModel.{0}) where
  bit : M.obj
  X : M.obj
  f : M.obj
  h : M.obj
  i : M.obj
  models : M.obj
  labels : M.obj
  charts : M.obj
  turn : Loom.GStarRound M

namespace Snapshot
variable {A B : Snapshot M}

def key (A : Snapshot M) :=
  M.ordered A.bit (probe M A.X A.f A.h A.i A.models A.labels A.charts A.turn)

def At (U n : M.obj) (A : Snapshot M) := M.app U n = A.key

theorem same (a : A.At U n) (b : B.At U n) : A = B := by
  obtain ⟨x,X,f,h,i,m,l,c,t⟩ := A
  obtain ⟨x',X',f',h',i',m',l',c',t'⟩ := B
  obtain ⟨rfl,eq⟩ := ordered_inj (M := M) (a.symm.trans b)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := probe_unique eq
  rfl

structure Fits (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ n : M.obj)
    (A : Snapshot M) : Prop where
  bit : M.mem A.bit M.two
  date : A.turn.n = M.succ n
  digit : M.app (M.app (M.app A.f p₀.book.Inputs) A.h) n = A.bit
  chart : Charted p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ A.X A.f A.h A.i A.models A.labels A.charts A.turn

end Snapshot

theorem StateAt.snapshot (cur : StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n (M.app U n)) :
    ∃ A : Snapshot M, A.At U n ∧ A.Fits p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ n := by
  obtain ⟨b,X,f,h,i,m,l,c,t,eq,bit,date,digit,chart⟩ := cur
  exact ⟨⟨b,X,f,h,i,m,l,c,t⟩,eq,bit,date,digit,chart⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

