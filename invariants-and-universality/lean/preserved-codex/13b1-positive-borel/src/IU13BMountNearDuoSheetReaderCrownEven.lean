import IU13BMountNearDuoSheetReaderCrown
import IU13BMountNearDuoSheetReaderLiftRoot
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}

include ex it
theorem Execution.even_chart (nw : M.mem n M.omega) (atA : Aₛ.At U n)
    (ih : ∀ j, M.mem j n → Crown M Clock U A j) :
    StageArrow M A M.empty (M.app Clock (M.succ n)) Aₛ.f := by
  have iw := (it.net.clk.1.2 _ (M.laws.infinity.1.2 _ nw)).1
  have nz : M.app Clock (M.succ n) ≠ M.empty := by
    rw [it.net.clk.2.2.1 _ nw]
    exact no_start _ _
  rcases index_split ex.ok nw with rfl|⟨j,jw,rfl⟩
  · obtain ⟨_,par,h⟩ := it.net.even (f := Aₛ.f) nw atA (.inl ⟨rfl,rfl⟩)
    exact it.direct iw nz (par.trans it.net.clk.2.1) h
  obtain ⟨C,D,P,F,H,g,v,ξ,π,c⟩ := ex.select jw
  obtain rfl := Snapshot.same atA c.2.1
  obtain ⟨_,par,h⟩ := it.net.even (f := g) nw c.2.1 (.inr ⟨j,π,jw,rfl,c.2.2.1⟩)
  have prior := ((ih _ (at_top _ _)).at_key c.1 c.2.1).1
  have edge := (Selected.even ex c jw).1
  apply it.lift_root iw nz par h prior _ edge.comp
  rw [it.net.at_even ex nw c.2.1]
  exact edge.next.cut.arrow.1

omit ex in
theorem Iterated.one_chart :
    StageArrow M A M.empty (M.succ M.empty) (M.app J (M.succ M.empty)) ∧
    Ident M (M.app V μ) (M.app J (M.succ M.empty)) := by
  have ini := it.net.initial (.inr (rfl : M.succ M.empty = M.succ M.empty))
  exact ⟨it.direct (M.laws.infinity.1.2 _ M.laws.infinity.1.1) (no_start _ _) ini.2.1 rfl,ini.2.2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

