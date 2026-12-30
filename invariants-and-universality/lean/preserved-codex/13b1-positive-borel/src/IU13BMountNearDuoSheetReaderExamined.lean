import IU13BMountNearDuoSheetReaderTestCheck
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

theorem Examine.elementary (p : Cut.LocalStock M P) (a : M.mem A P) (q : M.mem Q P)
    (hp : M.mem H P) (ix : Calculus.TruthCodes M P Q B I) (dir : Directory M A Q I H)
    (m : M.Map f A Q) (faith : Faithful M A Q f) (test : Examine M P A Q H I f) :
    Elementary M A Q f := by
  refine ⟨m,(Faithful.exact m).mp faith,?_⟩
  intro n nw S U s u D E matched x y xs yu same
  obtain ⟨k,_,ki⟩ := PairedTest.indexed nw s u matched ix
  have code := (dir D (M.ordered n k)).mpr ⟨_,_,_,_,_,rfl,nw,s,u,matched,ki⟩
  have h := p.stock.trans
  obtain ⟨dp,b⟩ := ordered_parts h (h _ hp _ code)
  obtain ⟨np,kp⟩ := ordered_parts h b
  have ep := (ix.typed _ _ _ ki).2.2.1
  have sx := (s _).mp xs
  have ty := (u _).mp yu
  exact test _ dp _ np _ kp _ ep (ValueAt.look h hp code) (ValueAt.look h ix.inside ki)
    _ (p.assignment a nw sx) _ (p.assignment q nw ty) sx ty ((ReadsOn.exact sx m ty).mpr same)

theorem StoreAt.from_domain (p : Cut.LocalStock M P) (a : M.mem A P) (q : M.mem Q P)
    (hp : M.mem H P) (ix : Calculus.TruthCodes M P Q B I) (dir : Directory M A Q I H)
    (incl : ∀ f, Elementary M A Q f → ReadsOn M U A Q h f π → M.atPair D i f) :
    StoreAt M P U A Q h π H I D i :=
  fun _ _ m faith r t => incl _ (t.elementary p a q hp ix dir m faith) r

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


