import IU13BMountNearDuoSheetReaderTestDirectory
import IU13BMountNearDuoSheetReaderFixedIndex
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

def ValueAt (M : ZFCModel.{0}) (P I k n E : M.obj) :=
  ∃ z, M.mem z P ∧ z = M.ordered n E ∧ M.atPair I k z

def ReadsOn (M : ZFCModel.{0}) (U A Q h f g : M.obj) :=
  ∀ x, M.mem x U → ∀ y, M.mem y A → ∀ z, M.mem z Q →
    M.atPair h x y → M.atPair f y z → M.atPair g x z

def Faithful (M : ZFCModel.{0}) (A Q f : M.obj) :=
  ∀ x, M.mem x A → ∀ y, M.mem y A → ∀ z, M.mem z Q →
    M.atPair f x z → M.atPair f y z → x = y

def Examine (M : ZFCModel.{0}) (P A Q H I f : M.obj) :=
  ∀ D, M.mem D P → ∀ n, M.mem n P → ∀ k, M.mem k P → ∀ E, M.mem E P →
    ValueAt M P H D n k → ValueAt M P I k n E →
    ∀ s, M.mem s P → ∀ t, M.mem t P → M.Map s n A → M.Map t n Q →
      ReadsOn M n A Q s f t → (M.mem s D ↔ M.mem t E)

def StoreAt (M : ZFCModel.{0}) (P U A Q h π H I D i : M.obj) :=
  ∀ f, M.mem f P → M.Map f A Q → Faithful M A Q f → ReadsOn M U A Q h f π →
    Examine M P A Q H I f → M.atPair D i f

theorem Faithful.exact (m : M.Map f A Q) :
    Faithful M A Q f ↔ M.InjOn f A := by
  constructor
  · intro p x y xa ya e
    exact p _ xa _ ya _ (m.2 _ xa).1 (m.2 _ xa).2 (e.symm ▸ (m.2 _ ya).2)
  exact fun inj _ xa _ ya _ _ a b => inj _ _ xa ya ((map_at m a).trans (map_at m b).symm)

theorem ReadsOn.exact (m : M.Map h U A) (p : M.Map f A Q) (w : M.Map g U Q) :
    ReadsOn M U A Q h f g ↔ ∀ x, M.mem x U → M.app g x = M.app f (M.app h x) := by
  constructor
  · intro z x xu
    have a := m.2 _ xu
    have b := p.2 _ a.1
    exact map_at w (z _ xu _ a.1 _ b.1 a.2 b.2)
  intro e x xu y _ z _ a b
  rw [←map_at p b,←map_at m a,←e x xu]
  exact (w.2 _ xu).2

theorem ValueAt.look (t : M.isTrans P) (ip : M.mem I P)
    (a : M.atPair I k (M.ordered n E)) : ValueAt M P I k n E :=
  ⟨_,(ordered_parts t (t _ ip _ a)).2,rfl,a⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


