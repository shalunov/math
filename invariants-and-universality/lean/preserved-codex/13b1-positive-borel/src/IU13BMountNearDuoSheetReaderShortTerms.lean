import IU13BMountNearDuoSheetReaderAllArity
import IU13BMountSmallGraph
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
variable {Q : M.obj}

theorem Wider.bound (h : Wider M X δ b) (ib : M.mem i b) : NoCofinalMap M X i b := by
  have gr := h _ ib
  intro f fx m cf
  obtain ⟨x,xb,hx⟩ := gr.2.2.2 _ fx m
  obtain ⟨j,jw,a⟩ := cf _ xb
  have z := m.2 _ jw
  have y := hx _ jw _ z.1 z.2
  rcases a with e|e
  · exact not_self M _ (e.symm ▸ y)
  exact not_self M _ ((ord_mem gr.1 xb).1 _ y _ e)

theorem Wider.partial (h : Wider M X δ b) (cut : RegularCut M X b H Q)
    (loc : Local M X) (wb : M.mem M.omega b) (ib : M.mem i b)
    (fx : M.mem f X) (typed : PartialFunctionOn M i Q f D) : M.mem f Q :=
  cut.partial_graph loc wb (cut.ordinals _ ib) (h.bound ib) fx typed

theorem Wider.terms (h : Wider M X δ b) (cut : RegularCut M X b H Q)
    (loc : Local M X) (wb : M.mem M.omega b) (ib : M.mem i b)
    (low : LowTerms M X i Q ρ E U) : Terms M Q i ρ E U := by
  intro x
  rw [low]
  constructor
  · rintro ⟨f,a,D,B,fx,ar,typed,rest⟩
    exact ⟨f,a,D,B,h.partial cut loc wb ib fx typed,ar,typed,rest⟩
  rintro ⟨f,a,D,B,fq,rest⟩
  exact ⟨f,a,D,B,loc.trans _ cut.inner _ fq,rest⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


