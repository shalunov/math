import IU13BMountNearDuoSheetReaderWideSelect
import IU13BMountWidthLocalCover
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
theorem indexed (core : Local M C) (cu : M.mem C U)
    (stock : Cut.LocalStock M U) (yu : M.mem Y U) (lu : M.mem L U)
    (h : Diagram M U M.omega C B Y j d ρ L l t) :
    Derived.IndexedSpan M C d ρ j C L := by
  have arrow := relative_map stock cu yu lu h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,I,ic,g,gc,J,_,h',_,sub,gm,ij,gh,read⟩ := h
  rw [←map_at arrow.elem.1 ij,←map_at arrow.elem.1 gh] at read
  have m : M.Map g I C :=
    ⟨gm.1,fun _ hi => ⟨edge_mem core.trans gc (gm.2 _ hi).2,(gm.2 _ hi).2⟩⟩
  exact ⟨I,g,ic,gc,sub,m,read⟩

theorem local_test (arrow : RelativeMap M C B Y j d ρ L l t)
    (span : Derived.IndexedSpan M C d ρ j C L)
    (kit : Derived.LocalKit M P C Y j d ρ I J D A E F H)
    (plane : Plane M C d ρ E F H T R Z G)
    (el : Elementary M C Z f) (co : Constants M C d G M.omega Z f)
    (wr : M.mem M.omega ρ) :
    (∀ i, M.mem i d → M.app f i = i) ∧ M.sub ρ (M.app f d) ∧ M.sub L Z ∧
    ∀ x, M.mem x C → ∀ y, M.mem y L → (M.mem y (M.app f x) ↔ M.mem y (M.app j x)) := by
  obtain ⟨c,fac⟩ := kit.factor plane
  obtain ⟨sub,fix⟩ := fac.fixes plane.trans arrow.closure (kit.cover plane fac span (fun _ h => h))
  have sq {x : M.obj} (h : M.mem x C) := kit.commutes plane fac co wr h
  have test x (xx : M.mem x C) y (yl : M.mem y L) :
      M.mem y (M.app f x) ↔ M.mem y (M.app j x) := by
    have v := fac.member _ _ (sub _ yl) (el.1.2 _ xx).1
    rw [fix _ yl,sq xx] at v
    exact v.symm
  refine ⟨?_,fun i ir => (test _ kit.crit _ (arrow.region _ ir)).mpr (arrow.jump i ir),sub,test⟩
  intro i ik
  have ix := kit.source.trans _ kit.crit _ ik
  have il := arrow.closure _ (arrow.region _ arrow.above) _ ik
  exact fac.inj _ _ (el.1.2 _ ix).1 (sub _ il)
    ((sq ix).trans ((arrow.fixed _ ik).trans (fix _ il).symm))
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
