import IU11121RowsCellBit
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

def CellTest (V : ZFCModel.{0}) (C E f p n i w : V.obj) :=
  ∀ x, QueryAt V f n x → ∃ t u c e, V.atPair p i t ∧ Forcing.Prefix V.toSets w i u ∧
    V.atPair C i c ∧ V.atPair E i e ∧ BitFixed V c e x t u

def CellDemand (V : ZFCModel.{0}) (C E e f p n i H : V.obj) :=
  ∀ w, V.mem w H ↔ V.atPair e w p ∧ CellTest V C E f p n i w

theorem cellTestD (V : ZFCModel.{0}) (C E f p n i w : Nat) :
    V.D (fun z => CellTest V (z C) (z E) (z f) (z p) (z n) (z i) (z w)) := by
  unfold CellTest QueryAt
  repeat' first | apply bitFixedD | apply prefixD | apply D.atPair | apply D.orderedEq |
    apply D.every | apply D.imp | apply D.some | apply D.both

theorem cellDemandD (V : ZFCModel.{0}) (C E e f p n i H : Nat) :
    V.D (fun z => CellDemand V (z C) (z E) (z e) (z f) (z p) (z n) (z i) (z H)) := by
  unfold CellDemand
  repeat' first | apply cellTestD | apply D.iff | apply D.atPair | apply D.atom |
    apply D.every | apply D.both

theorem cell_demand (book : ScaleBook D₀) (f p n i : V.obj) :
    ∃ H, V.sub H D₀.presentation.carrier ∧
      CellDemand V book.conditions book.edges D₀.presentation.edges f p n i H := by
  obtain ⟨H,r⟩ := V.cut D₀.presentation.carrier (push book.conditions (push book.edges
    (push D₀.presentation.edges (push f (push p (push n (V.env i)))))))
    (fun z => V.atPair (z 3) (z 0) (z 5) ∧ CellTest V (z 1) (z 2) (z 4) (z 5) (z 6) (z 7) (z 0))
    ((D.atPair V 3 0 5).both (cellTestD V 1 2 4 5 6 7 0))
  refine ⟨H,fun _ m => ((r _).mp m).1,fun w => ⟨fun m => ((r _).mp m).2,fun m => ?_⟩⟩
  exact (r _).mpr ⟨(D₀.presentation.valid _).mpr ((D₀.presentation.edge _ _).mp m.1).1,m⟩

theorem cell_dense [Countable V.obj] (clock : CellClock V A f)
    (book : ScaleBook D₀) (hp : D₀.order.valid p) (mi : V.mem i J) (dp : Dom V.toSets p i)
    (hd : CellDemand V book.conditions book.edges D₀.presentation.edges f p n i H) :
    DenseBelow D₀.order p H := by
  refine ⟨fun _ m => (D₀.presentation.edge _ _).mp ((hd _).mp m).1,?_⟩
  intro q qp
  by_cases ask : ∃ x, QueryAt V f n x
  · obtain ⟨x,hx⟩ := ask
    obtain ⟨u,pu⟩ := prefix_exists V q i
    obtain ⟨v,vu,fix⟩ := bit_decision (book.table.code i mi) (valid_prefix qp.1.1 mi pu).1
      x (V.app p i)
    obtain ⟨w,wq,pv⟩ := lift_initial mi qp.1 pu vu
    refine ⟨w,(hd _).mpr ⟨(D₀.presentation.edge _ _).mpr (wq.trans qp),?_⟩,wq⟩
    intro y hy
    obtain rfl := clock.same hx hy
    have sp : Supported V J p := hp.1.1
    exact ⟨_,_,_,_,sp.at dp,pv,(book.table.conditions _ mi _).mpr rfl,
      (book.table.edges _ mi _).mpr rfl,fix⟩
  exact ⟨q,(hd _).mpr ⟨(D₀.presentation.edge _ _).mpr qp,
    fun _ h => (ask ⟨_,h⟩).elim⟩,Forcing.self qp.1⟩

end
end IU11121.Spectra.FreshRows
