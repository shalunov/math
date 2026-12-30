import IU13BMountNearDuoSheetReaderDownOrder
import IU13BMountNearDuoSheetReaderDownLabels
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
variable {κ Q : M.obj}
variable (fold : Counted M X A B f)
variable (pa : M.mem P A) (ka : M.mem κ A) (ra : M.mem ρ A) (ea : M.mem E A)
variable (fa : M.mem F A) (ha : M.mem H A) (ba : M.mem K A) (la : M.mem l A) (ta : M.mem t A)

include fold pa ka ra ea fa ha ba la ta in
theorem Counted.tables (ty : M.isTrans P) (loc : Local M (M.app f P))
    (src : SourceTables M P κ ρ E F H K l t) :
    SourceTables M (M.app f P) (M.app f κ) (M.app f ρ) (M.app f E)
      (M.app f F) (M.app f H) (M.app f K) (M.app f l) (M.app f t) := by
  obtain ⟨σ,el,undo,_⟩ := fold.inverse pa
  have k' := (fold.mem ka pa).mpr src.crit
  have r' := (fold.mem ra pa).mpr src.supp
  have e' := (fold.mem ea pa).mpr src.unary
  have f' := (fold.mem fa pa).mpr src.binary
  have h' := (fold.mem ha pa).mpr src.ternary
  have s' := (fold.mem ba pa).mpr src.book
  have l' := (fold.mem la pa).mpr src.coordinates.left
  have t' := (fold.mem ta pa).mpr src.coordinates.right
  have source : SourceTables M P (M.app σ (M.app f κ)) (M.app σ (M.app f ρ))
      (M.app σ (M.app f E)) (M.app σ (M.app f F)) (M.app σ (M.app f H))
      (M.app σ (M.app f K)) (M.app σ (M.app f l)) (M.app σ (M.app f t)) := by
    rw [undo _ ka src.crit,undo _ ra src.supp,undo _ ea src.unary,undo _ fa src.binary,
      undo _ ha src.ternary,undo _ ba src.book,undo _ la src.coordinates.left,
      undo _ ta src.coordinates.right]
    exact src
  have c₀ := loc.toFiniteCore
  exact ⟨k',r',e',f',h',s',issued_down el ty k' r' e' f' loc source.domains,
    decoder_down c₀ el ty k' r' e' f' l' t' source.coordinates,
    cube_down c₀ el ty k' r' e' f' h' source.boolean,
    normal_down c₀ el ty k' r' f' h' source.normal,
    layers_down c₀ el ty k' r' f' s' source.cylinders,
    complete_down c₀ el ty k' r' s' source.complete⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


