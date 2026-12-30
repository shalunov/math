import IU13BMountNearDuoSheetReaderWorkshop
import IU13BMountFullStep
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
variable {Q π H' : M.obj}
def SameImages (M : ZFCModel.{0}) (π σ β C : M.obj) :=
  M.app π β = M.app σ β ∧ M.app π C = M.app σ C ∧
  ∀ x, M.mem x C → M.app π x = M.app σ x

theorem images_of_window
    (l : Window M Z F β C) (r : Window M Y H β C)
    (q : Stocked M Q) (x : Stocked M X)
    (pred : Elementary M Z Q π) (issuer : Elementary M Y X σ)
    (agree : SameImages M π σ β C) (tc : M.mem τ C) (dc : M.mem D C) :
    AgreeOn M X Q (M.app σ τ) (M.app σ D) ∧
    (∀ f d, M.mem f Y → PartialFunctionOn M τ D f d → M.app π f = M.app σ f) := by
  obtain ⟨wb,sz,_,I,z,_⟩ := l
  obtain ⟨_,sy,_,J,y,_⟩ := r
  obtain ⟨p,_⟩ := regular_image z wb pred q.trans sz
  obtain ⟨s,w⟩ := regular_image y wb issuer x.trans sy
  rw [agree.1,agree.2.1] at p
  have ty := y.hist.trans
  have u := ty _ y.inner
  have ly := x.toLocal.down issuer ty (ty _ y.hist.height _ wb)
  refine ⟨lower_agree p s q.toLocal x.toLocal w
    ((issuer.mem_iff (u _ tc) y.inner).mpr tc) ((issuer.mem_iff (u _ dc) y.inner).mpr dc),?_⟩
  intro f d fy pf
  apply agree.2.2
  apply within_window y ly wb tc dc fy
  intro p pf'
  obtain ⟨j,jd,rfl⟩ := pf.2.map.1 _ pf'
  exact ⟨_,_,pf.1 _ jd,(pf.2.map.2 _ jd).1,rfl⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


