import IU13BMountNearDuoSheetReaderUniformBook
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
def UseBit (M : ZFCModel.{0}) (b l r key : M.obj) :=
  (b = M.empty ∧ key = l) ∨ (b = M.one ∧ key = r)

def OutputOf (M : ZFCModel.{0}) (result b key : M.obj) :=
  ∃ P F H N g h v ξ models' labels' charts' left right, result = bundle M P F H N g h v ξ models' labels' charts' left right ∧ UseBit M b left right key

theorem UseBit.unique {y' : M.obj} (p : UseBit M b l r y) (q : UseBit M b l r y') : y = y' := by
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (q.resolve_right (fun x => IU11121.Forcing.one_ne M.laws x.1.symm)).2.symm
  exact (q.resolve_left (fun x => IU11121.Forcing.one_ne M.laws x.1)).2.symm

theorem OutputOf.unique {y' : M.obj} (p : OutputOf M a b y) (q : OutputOf M a b y') :
    y = y' := by
  obtain ⟨P,F,H,N,g,h,v,ξ,models',labels',charts',left,right,rfl,bit⟩ := p
  obtain ⟨P',F',H',N',g',h',v',ξ',models'',labels'',charts'',left',right',e,q⟩ := q
  unfold bundle at e
  iterate 11 replace e := (ordered_inj (M := M) e).2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  exact bit.unique q

theorem OutputOf.inside (p : OutputOf M a b y) (td : M.isTrans D) (m : M.mem a D) :
    M.mem y D := by
  obtain ⟨P,F,H,N,g,h,v,ξ,models',labels',charts',left,right,rfl,bit⟩ := p
  unfold bundle at m
  iterate 11 replace m := (ordered_parts td m).2
  rcases bit with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact (ordered_parts td m).1
  exact (ordered_parts td m).2

theorem code_output (_ok : DefaultEmpty M) (a b c : Nat) :
    CodeWith M (fun q => OutputOf M (q a) (q b) (q c)) := by
  unfold OutputOf bundle UseBit
  playcode _ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

