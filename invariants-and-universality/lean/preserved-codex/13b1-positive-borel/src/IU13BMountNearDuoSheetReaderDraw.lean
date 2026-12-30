import IU13BMountNearDuoSheetReaderUnprobe
import IU13BMountNearDuoSheetReaderFeed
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

def Draw (M : ZFCModel.{0}) (Clock K z q y : M.obj) :=
  ∃ x a n b result, q = M.ordered x a ∧ Unprobe M a n ∧ Feed M Clock z n b ∧
    result = M.app K a ∧ OutputOf M result b y

theorem code_draw (ok : DefaultEmpty M) (Clock K : M.obj) (z q y : Nat) :
    CodeWith M (fun s => Draw M Clock K (s z) (s q) (s y)) := by
  unfold Draw
  iterate 5 apply CodeWith.some
  apply CodeWith.both
  · playcode ok
  apply CodeWith.both
  · apply code_unprobe ok
  apply CodeWith.both
  · apply code_feed ok Clock
  apply CodeWith.both
  · playcode ok
  apply code_output ok

theorem Draw.unique {y' : M.obj} (a : Draw M Clock K z q y) (b : Draw M Clock K z q y') :
    y = y' := by
  obtain ⟨x,p,n,i,_,rfl,u,f,rfl,r⟩ := a
  obtain ⟨x',p',n',i',_,e,u',f',rfl,r'⟩ := b
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain rfl := u.unique u'
  obtain rfl := f.unique f'
  exact r.unique r'

theorem Draw.inside (a : Draw M Clock K z q y)
    (td : M.isTrans D) (map : M.Map K D D) (qd : M.mem q D) : M.mem y D := by
  obtain ⟨_,_,_,_,_,rfl,_,_,rfl,out⟩ := a
  exact out.inside td (map.2 _ (ordered_parts td qd).2).1

theorem UniformBook.read
    (book : UniformBook p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ D K)
    (cur : Charted p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ i models labels charts r₁)
    (m : M.mem (M.ordered a (probe M X f h₀ i models labels charts r₁)) D)
    (inp : Feed M Clock z r₁.n b) :
    ∃ P F H N g h v ξ models' labels' charts' key,
      JointMove p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ i models labels charts r₁ P F H N g h v ξ models' labels' charts' ∧
      RealizedTurn p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ f h₀ i r₁ N g h v ξ models' labels' charts' b key ∧
      Draw M Clock K z (M.ordered a (probe M X f h₀ i models labels charts r₁)) key := by
  obtain ⟨P,F,H,N,g,h,v,ξ,ms,ls,cs,left,right,eq,joint,all⟩ :=
    book.answer _ _ _ _ _ _ _ _ (ordered_parts book.trans m).2 cur
  obtain ⟨key,tag,resp⟩ := all b inp.1
  exact ⟨P,F,H,N,g,h,v,ξ,ms,ls,cs,key,joint,resp,a,_,r₁.n,b,_,rfl,
    ⟨X,f,h₀,i,models,labels,charts,r₁,rfl,rfl⟩,inp,rfl,
    P,F,H,N,g,h,v,ξ,ms,ls,cs,left,right,eq,tag⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

