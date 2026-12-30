import IU13BMountNearDuoSheetReaderShelters
import IU13BMountNearDuoSheetReaderSliceTable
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
structure IssuerRow (M : ZFCModel.{0}) (X P C j D A E : M.obj) : Prop extends
    SliceTable M C P j D A E where
  power : ∃ I J, M.mem I C ∧ PowAt M X D I ∧ PowAt M C D I ∧ PowAt M P A J ∧ M.Map E I J

theorem issuer_row (tx : M.isTrans X) (cx : M.mem C X) (cover : Shelters M X β C)
    (dc : M.mem D C) (h : SliceTable M C P j D A E) : IssuerRow M X P C j D A E := by
  obtain ⟨I,J,ps,pt,em⟩ := h.table
  have px : PowAt M X D I := fun y => (ps y).trans
    ⟨fun a => ⟨tx _ cx _ a.1,a.2⟩, fun a => ⟨cover.2.2.2.1 _ dc _ a.1 a.2,a.2⟩⟩
  obtain ⟨Q,qc,qr⟩ := cover.2.2.2.2 _ dc
  have eq := M.laws.ext I Q (fun y => (px y).trans
    ⟨fun a => (qr _ a.1).mpr a.2, fun a =>
      ⟨tx _ (tx _ cx _ qc) _ a,(qr _ (tx _ (tx _ cx _ qc) _ a)).mp a⟩⟩)
  subst Q
  exact ⟨h,I,J,qc,px,ps,pt,em⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
