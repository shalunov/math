import IU13BMountNearDuoSheetReaderExistRoute
import IU13BMountNearDuoSheetReaderUniqueRoute
import IU13BMountNearDuoSheetReaderRouteCode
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

structure Network (M : ZFCModel.{0}) (Clock Z U G L O J : M.obj) : Prop where
  clk : HistoryMark.GStarBinaryClock M Clock
  carriers : ∃ D, M.Map L M.omega D
  parents : ∃ D, M.Map O M.omega D
  edges : ∃ D, M.Map J M.omega D
  trace : ∀ i, M.mem i M.omega → Route M Clock Z U G i (M.app L i) (M.app O i) (M.app J i)

include ex in
theorem Execution.network :
    ∃ L O J, Network M Clock (M.app V μ) U G L O J := by
  let Z := M.app V μ
  let atN := Route M Clock Z U G
  have x : CodeWith M (fun q => ∃ m f, atN (q 1) (q 0) m f) := by
    iterate 2 apply CodeWith.some
    exact code_route ex.ok Clock Z U G 3 2 1 0
  have y : CodeWith M (fun q => ∃ X f, atN (q 1) X (q 0) f) := by
    iterate 2 apply CodeWith.some
    exact code_route ex.ok Clock Z U G 3 1 2 0
  have z' : CodeWith M (fun q => ∃ X m, atN (q 1) X m (q 0)) := by
    iterate 2 apply CodeWith.some
    exact code_route ex.ok Clock Z U G 3 1 0 2
  obtain ⟨a,L,l,read⟩ := choose_internal (P := fun i X => ∃ m f, atN i X m f)
    M.omega x (fun _ iw => ex.route iw)
  obtain ⟨b,O,o,par⟩ := choose_internal (P := fun i m => ∃ X f, atN i X m f)
    M.omega y (fun _ iw => by obtain ⟨X,m,f,r⟩ := ex.route iw; exact ⟨m,X,f,r⟩)
  obtain ⟨c,J,h,arr⟩ := choose_internal (P := fun i f => ∃ X m, atN i X m f)
    M.omega z' (fun _ iw => by obtain ⟨X,m,f,r⟩ := ex.route iw; exact ⟨f,X,m,r⟩)
  have clk := ex.system.clk
  refine ⟨L,O,J,clk,⟨_,l⟩,⟨_,o⟩,⟨_,h⟩,?_⟩
  intro i iw
  obtain ⟨m,f,left⟩ := read i iw
  obtain ⟨_,_,mid⟩ := par i iw
  obtain ⟨_,_,right⟩ := arr i iw
  rw [←(Route.unique clk left mid).2.1,←(Route.unique clk left right).2.2]
  exact left

theorem Network.read (net : Network M Clock Z U G L O J) (iw : M.mem i M.omega)
    (r : Route M Clock Z U G i X m f) :
    M.app L i = X ∧ M.app O i = m ∧ M.app J i = f :=
  Route.unique net.clk (net.trace _ iw) r
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

