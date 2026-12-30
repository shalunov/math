import IU13BMountNearDuoSheetReaderGroundSections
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
structure SliceTable (M : ZFCModel.{0}) (X P j D A E : M.obj) : Prop where
  table : ∃ I J, PowAt M X D I ∧ PowAt M P A J ∧ M.Map E I J
  read : ∀ S, M.mem S X → M.sub S D → ∀ i,
    M.mem i (M.app E S) ↔ M.mem i A ∧ M.mem i (M.app j S)

theorem section_read (tr : M.isTrans P) (xp : M.mem X P)
    (jm : M.Map j X Y) (law : SectionTable M P X Y j D A E) :
    SliceTable M X P j D A E := by
  obtain ⟨I,ip,J,jp,dom,cod,em,read⟩ := law
  have ps : PowAt M X D I := fun x => ⟨fun h => (dom _ (tr _ ip _ h)).mp h,
    fun h => (dom _ (tr _ xp _ h.1)).mpr h⟩
  have pt : PowAt M P A J := fun y => ⟨fun h =>
    ⟨tr _ jp _ h,(cod _ (tr _ jp _ h)).mp h⟩,fun h => (cod _ h.1).mpr h.2⟩
  refine ⟨⟨I,J,ps,pt,em⟩,?_⟩
  intro S sx sd i
  have si := (ps _).mpr ⟨sx,sd⟩
  obtain ⟨fj,y⟩ := em.2 _ si
  obtain ⟨jy,js⟩ := jm.2 _ sx
  have sub := ((pt _).mp fj).2
  exact ⟨fun h => ⟨sub _ h,(read _ si _ fj y _ jy js i (sub _ h)).mp h⟩,fun h =>
    (read _ si _ fj y _ jy js i h.1).mpr h.2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
