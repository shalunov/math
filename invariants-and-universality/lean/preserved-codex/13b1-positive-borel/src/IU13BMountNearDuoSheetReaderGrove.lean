import IU13BMountNearDuoSheetReaderExtendLine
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
variable {left right : M.obj}

structure Grove (M : ZFCModel.{0}) (L O J : M.obj) : Prop where
  ok : DefaultEmpty M
  bank : ∃ D, M.Map L M.omega D
  trans : ∀ i, M.mem i M.omega → M.isTrans (M.app L i)
  parent : ∀ i, M.mem i M.omega → i ≠ M.empty → M.mem (M.app O i) i
  edge : ∀ i, M.mem i M.omega → Elementary M (M.app L (M.app O i)) (M.app L i) (M.app J i)

def Certified (M : ZFCModel.{0}) (L O J j : M.obj) :=
  ∀ i f, Line M L O J i j f → M.mem i j ∨ i = j

def LineSound (M : ZFCModel.{0}) (L O J j : M.obj) :=
  ∀ i f, Line M L O J i j f → Elementary M (M.app L i) (M.app L j) f ∧
    ∀ g, Line M L O J i j g → f = g

theorem code_certified (ok : DefaultEmpty M) (L O J : M.obj) :
    CodeWith M (fun q => Certified M L O J (q 0)) := by
  unfold Certified
  iterate 2 apply CodeWith.every
  apply CodeWith.imp (code_line ok L O J 1 2 0)
  playcode ok

theorem code_sound (ok : DefaultEmpty M) (L O J : M.obj) :
    CodeWith M (fun q => LineSound M L O J (q 0)) := by
  unfold LineSound
  iterate 2 apply CodeWith.every
  apply CodeWith.imp (code_line ok L O J 1 2 0)
  apply CodeWith.both
  · have test : CodeWith M (fun q => ∃ X Y, X = M.app L (q 1) ∧ Y = M.app L (q 2) ∧
        Elementary M X Y (q 0)) := by
      iterate 2 apply CodeWith.some
      iterate 2
        apply CodeWith.both
        · playcode ok
      exact code_elementary ok 1 0 2
    exact test.congr (fun _ => ⟨fun ⟨_,_,rfl,rfl,h⟩ => h, fun h => ⟨_,_,rfl,rfl,h⟩⟩)
  apply CodeWith.every
  apply CodeWith.imp (code_line ok L O J 2 3 0)
  playcode ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

