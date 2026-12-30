import IU13BMountNearDuoSheetReaderValidState
import IU13BMountNearDuoSheetReaderDraw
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

def InitialKey (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ P g models labels charts : M.obj)
    (r : Loom.GStarRound M) (b a : M.obj) :=
  ∃ y, ∃ r₂ : Loom.GStarRound M, ∃ i,
    a = M.ordered b (probe M P g y i models labels charts r₂) ∧
    StateAt p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ M.empty a ∧
    Following p₀ I₀ E₀ (origin M) r g P d τ₀ w₀ M.empty b b y r₂ i

def OpeningKeys (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z u τ₀ w₀ left right : M.obj) :=
  ∃ P g ms ls cs, M.app ms M.empty = Z ∧ M.app ls M.empty = M.empty ∧
    ∃ r : Loom.GStarRound M, Turn p₀ (origin M) r ∧ r.n = M.empty ∧ r.u = u ∧
      r.k = M.empty ∧ r.s = M.empty ∧ r.t = M.empty ∧
      InitialKey p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ P g ms ls cs r M.empty left ∧
      InitialKey p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ P g ms ls cs r M.one right

theorem RecordedOpening.keys
    (op : RecordedOpening p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀) :
    ∃ left right, OpeningKeys p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ left right := by
  obtain ⟨_,P,g,ms,ls,mv,lv,r,turn,n,eu,k,s,t,go⟩ := op
  obtain ⟨cs,mc,_⟩ := first_graph M M.empty
  have init (b) (bb : M.mem b M.two) :
      ∃ key, InitialKey p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ P g ms ls cs r b key := by
    obtain ⟨y,r₂,i,rec',next,one,bit⟩ := go b bb
    exact ⟨_,y,r₂,i,rfl,⟨b,P,g,y,i,ms,ls,cs,r₂,rfl,bb,one,bit,rec',first_chart one mc⟩,next⟩
  obtain ⟨left,l⟩ := init M.empty ((IU11121.Forcing.two_iff M.laws _).mpr (.inl rfl))
  obtain ⟨right,q⟩ := init M.one ((IU11121.Forcing.two_iff M.laws _).mpr (.inr rfl))
  exact ⟨left,right,P,g,ms,ls,cs,mv,lv,r,turn,n,eu,k,s,t,l,q⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

