import IU13BMountNearDuoSheetReaderSiteDescent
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

def Marking (M : ZFCModel.{0}) (D E α r : M.obj) :=
  M.Ordinal α ∧ M.Map r D α ∧
    ∀ t u a b, M.atPair E t u → M.atPair r t a → M.atPair r u b → M.mem b a

def MarksFor (M : ZFCModel.{0}) (x y : M.obj) :=
  ∃ D E α r, x = M.ordered D E ∧ y = M.ordered α r ∧ Marking M D E α r

theorem marks_code (M : ZFCModel.{0}) :
    CodeWith M (fun q => MarksFor M (q 1) (q 0)) := by
  apply from_formula
  unfold MarksFor Marking Sets.Ordinal Sets.isTrans
  sets16410

def ScoreBook (M : ZFCModel.{0}) (S H : M.obj) :=
  ∀ D E, M.sub D S → (∀ x, M.mem x E → ∃ t u, M.mem t D ∧ M.mem u D ∧ x = M.ordered t u) →
    (∃ α r, Marking M D E α r) → ∃ α r, M.mem α H ∧ M.mem r H ∧ Marking M D E α r

theorem score_book (M : ZFCModel.{0}) (S : M.obj) : ∃ H, ScoreBook M S H := by
  obtain ⟨T,p⟩ := M.cartesian S S
  obtain ⟨U,q⟩ := M.cartesian (M.power S) (M.power T)
  obtain ⟨H,sub,tr,_,close⟩ := CodeWith.pool (Q := MarksFor M) (marks_code M) U
  refine ⟨H,?_⟩
  rintro D E ds es ⟨α,r,m⟩
  have et : M.sub E T := by
    intro x xe
    obtain ⟨t,u,td,ud,rfl⟩ := es _ xe
    exact (p _).mpr ⟨_,_,ds _ td,ds _ ud,rfl⟩
  have z := sub _ ((q (M.ordered D E)).mpr
    ⟨_,_,(M.laws.power_spec _ _).mpr ds,(M.laws.power_spec _ _).mpr et,rfl⟩)
  obtain ⟨b,bh,D',E',β,f,e,rfl,h⟩ := close _ z ⟨_,D,E,α,r,rfl,rfl,m⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  exact ⟨_,_,(ordered_parts tr bh).1,(ordered_parts tr bh).2,h⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


