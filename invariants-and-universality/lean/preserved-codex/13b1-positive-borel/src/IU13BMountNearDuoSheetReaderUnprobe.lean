import IU13BMountNearDuoSheetReaderTailChoice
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
def Unprobe (M : ZFCModel.{0}) (a n : M.obj) :=
  ∃ X f h i models labels charts, ∃ r : Loom.GStarRound M,
    a = probe M X f h i models labels charts r ∧ n = r.n

theorem Unprobe.unique (p : Unprobe M a n) (q : Unprobe M a j) : n = j := by
  obtain ⟨_,_,_,_,_,_,_,r,rfl,rfl⟩ := p
  obtain ⟨_,_,_,_,_,_,_,r',eq,rfl⟩ := q
  exact congrArg Loom.GStarRound.n (probe_unique eq).2.2.2.2.2.2.2

theorem code_unprobe (_ok : DefaultEmpty M) (a n : Nat) :
    CodeWith M (fun q => Unprobe M (q a) (q n)) := by
  have test : CodeWith M (fun q => ∃ X f h i models labels charts l k t u w x s,
      q a = probe M X f h i models labels charts ⟨q n,l,k,t,u,w,x,s⟩) := by
    simp only [probe,Loom.packet]
    playcode _ok
  apply test.congr
  intro q
  constructor
  · rintro ⟨X,f,h,i,m,z,c,l,k,t,u,w,x,s,e⟩
    exact ⟨X,f,h,i,m,z,c,⟨q n,l,k,t,u,w,x,s⟩,e,rfl⟩
  rintro ⟨X,f,h,i,m,z,c,r,e,v⟩
  refine ⟨X,f,h,i,m,z,c,r.l,r.k,r.t,r.u,r.w,r.x,r.s,?_⟩
  rw [v]
  exact e
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

