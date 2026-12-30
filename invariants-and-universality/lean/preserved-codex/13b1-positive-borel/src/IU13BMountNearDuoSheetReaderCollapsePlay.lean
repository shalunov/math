import IU13BMountNearDuoSheetReaderShiftedFlights
import IU13BMountNearDuoSheetReaderAllArity
import IU13BMountNearDuoSheetReaderAnchorTable
import IU13BMountNearDuoSheetReaderBroadHull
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


variable {Q Λ Ψ Δ Ξ Y₀ W₁ D₀ α₀ r₀ : M.obj}
variable (cp : Comparison M δ W d (M.app V μ) Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C Q Λ Ψ Δ Ξ)
variable (tbl : PlaceTable M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q D₀)

variable {S₀ : M.obj}
variable (fr : ScoreFrame p₀ Q S₀ H) (entry : M.mem (M.ordered Q H) (M.app V μ))

variable {ζ₀ ζ₁ g₀ B₁ : M.obj}
variable (sc : Scale M δ H ζ₀ ζ₁ g₀) (lx : M.mem ζ₁ (M.app V μ))

variable (res : Reserve p₀ Q S₀ H ζ₀ ζ₁ g₀ N)
variable (j₀ : M.mem (provision M Q H ζ₁ N) (M.app V μ))

variable {X₂ A₂ B₂ f₂ Ξ₂ Z₁ Z₂ : M.obj}

def Copies (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ U G A C N A₂ f₂ Z₁ Z₂ : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ (Aₛ Bₛ : Snapshot M) P F₀ H g v ξ π,
    Selected p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G n Aₛ Bₛ P F₀ H g v ξ π →
    let i := M.app Clock (M.succ n)
    let u := M.succ i
    let j := M.app Clock (M.succ (M.succ n))
    let a := M.succ (M.app Clock Aₛ.turn.l)
    M.mem Aₛ.i A₂ ∧ M.mem v A₂ ∧ M.mem ξ A₂ ∧
    MovingCopy M δ A C N A₂ f₂ Z₁ Z₂ i u j g Aₛ.i ξ ∧
    (Aₛ.turn.k ≠ M.empty → ∃ τ, MovingCopy M δ A C N A₂ f₂ Z₁ Z₂ a i u π τ Aₛ.i) 
def RootMap (M : ZFCModel.{0}) (P Z₂ A₂ f₂ : M.obj) :=
  Stocked M P ∧ ∃ j n, M.mem j P ∧ Elementary M (M.app Z₂ M.empty) P j ∧
    M.mem n P ∧ M.Map n (M.app Z₂ M.empty) M.omega ∧ M.InjOn n (M.app Z₂ M.empty) ∧
    ∀ x, M.mem x A₂ → M.mem x P → M.app j (M.app f₂ x) = x

structure CollapsedPlay (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ U G L T A F C ζ₁ N B₁ X₂ A₂ B₂ f₂ Ξ₂ Z₁ Z₂ : M.obj) : Prop where
  fall : RegularFall M δ L T A C ζ₁ N B₁
  uniform : UniformGrades M L δ B₁
  original : OriginalCuts M L B₁ C N Z₁
  hull : SecondHull M δ L T A F C ζ₁ N B₁ X₂ A₂ B₂ f₂ Ξ₂
  levels : CutTable M L B₁ C N f₂ Z₂
  widths : UniformGrades M (M.app f₂ L) (M.app f₂ δ) (M.app f₂ B₁)
  localAt : ∀ i, M.mem i M.omega → Local M (M.app (M.app f₂ L) i) ∧ Local M (M.app Z₂ i) ∧
    IU13B2.Dyadic.Count M (M.app Z₂ i)
  start : RootMap M (M.app N (M.app B₁ M.empty)) Z₂ A₂ f₂
  copies : Copies p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ U G A C N A₂ f₂ Z₁ Z₂

include ex it cp res j₀ in
theorem Comparison.collapsed_play
    (rank : CopyPositionRank M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q) (params : List M.obj) :
    ∃ B₁ X₂ A₂ B₂ f₂ Ξ₂ Z₁ Z₂,
      CollapsedPlay p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G L T A F C ζ₁ N B₁ X₂ A₂ B₂ f₂ Ξ₂ Z₁ Z₂ ∧
      ∀ x ∈ params, M.mem x A₂ := by
  obtain ⟨_,_,hist⟩ := res.record ex.data.seed.room.cut.stock.trans j₀
  obtain ⟨B₁,rf,wide⟩ := Comparison.regular_all ex it cp res j₀ rank
  obtain ⟨Z₁,oc⟩ := rf.original_cuts ex.ok
  obtain ⟨D₁,D₂,Picker,file⟩ := desk_exists ex.ok a₁.inc.1.1 L A
  obtain ⟨X₂,A₂,B₂,f₂,Ξ₂,h₂,all⟩ :=
    RegularFall.second ex it rf cp.roots hist.book hist.height
      (Picker :: D₂ :: M.app W δ :: U :: p₀.book.Tape :: e₁.atoms.domain :: params)
  simp only [List.forall_mem_cons] at all
  obtain ⟨keep,high,low,ua,tp',dom',extra⟩ := all
  obtain ⟨Z₂,ct⟩ := SecondHull.levels h₂ ex.ok
  have a := SecondHull.anchor ex rf cp.roots hist.book hist.height h₂ res.book res.scale.target.1.1 ct
  refine ⟨_,_,_,_,_,_,_,_,⟨rf,wide,oc,h₂,ct,SecondHull.wider rf h₂ wide,
    fun _ iw => SecondHull.local_at ex cp.roots h₂ ct iw,a,?_⟩,extra⟩
  intro n nw S B P F₀ H g v ξ π s
  exact Selected.moving_copies ex it rf cp.roots hist.book h₂ ct s wide oc file keep high low ua tp' dom' nw

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


