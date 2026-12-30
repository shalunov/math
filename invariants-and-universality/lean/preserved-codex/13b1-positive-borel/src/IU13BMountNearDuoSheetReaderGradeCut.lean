import IU13BMountNearDuoSheetReaderShiftGrade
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

theorem Grade.regular (gr : Grade M X M.omega δ b)
    (h : History M X α F) (ba : M.mem b α) (atB : M.atPair F b B) :
    RegularCut M X b F B := by
  refine ⟨h.lower ba,atB,?_,?_⟩
  · intro i ib
    obtain ⟨t,tb,it⟩ := gr.2.2.1 _ ib
    have sub : M.sub (M.succ i) t := by
      intro x xi
      rcases (M.mem_succ _ _).mp xi with l|rfl
      · exact (ord_mem gr.1 tb).1 _ it _ l
      exact it
    rcases ord_compare (next_ordinal (ord_mem gr.1 ib)) (ord_mem gr.1 tb) with rev|lt
    · have eq := M.laws.ext _ _ fun _ => ⟨sub _,rev _⟩
      rwa [eq]
    exact gr.1.1 _ tb _ lt
  intro f fx m cf
  obtain ⟨x,xb,hx⟩ := gr.2.2.2 _ fx m
  obtain ⟨i,iw,a⟩ := cf _ xb
  have z := m.2 _ iw
  have y := hx _ iw _ z.1 z.2
  rcases a with e|e
  · exact not_self M _ (e.symm ▸ y)
  exact not_self M _ ((ord_mem gr.1 xb).1 _ y _ e)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


