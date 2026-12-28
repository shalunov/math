import IU11121RowsMarkedCode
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

def ReadyIndex (d : MeasuredIteration V Z J) (book : ScaleBook d) (h p i : V.obj) :=
  ∃ mi : V.mem i J, ∃ x y j, V.atPair book.scales i (V.ordered x y) ∧
    V.atPair h i j ∧ V.mem j V.omega ∧ Dom V.toSets p i ∧
    ∀ u, Forcing.Prefix V.toSets p i u →
      CoordinateReady (book.table.code i mi) (Forcing.kind V.toSets Z i)
        u x y (d.stages i).carrier (V.app p i) j

def MadeMove (d : MeasuredIteration V Z J) (book : ScaleBook d) (h p q i : V.obj) :=
  ∃ mi : V.mem i J, ∃ x y j, V.atPair book.scales i (V.ordered x y) ∧
    V.atPair h i j ∧ Dom V.toSets p i ∧ Dom V.toSets q i ∧
    ProtectStep d i x y j p q (book.table.code i mi) (Forcing.kind V.toSets Z i)

theorem marked_iff [Countable V.obj] (fr : MoveFormula .random φ) (fs : MoveFormula .star ψ)
    (book : ScaleBook D₀) (mi : V.mem i J) (hp : D₀.order.valid p) (hq : D₀.order.valid q) :
    Marked V φ ψ Z book.conditions book.edges book.carriers book.scales h p q i ↔
      MadeMove D₀ book h p q i := by
  let P := book.table.code i mi
  have sp : Supported V J p := hp.1.1
  have sq : Supported V J q := hq.1.1
  constructor
  · rintro ⟨c,e,a,x,y,b,t,j,k,u,mc,me,ma,l,m,n,w,chk,pu,r,s⟩
    obtain rfl := (book.table.conditions i mi _).mp mc
    obtain rfl := (book.table.edges i mi _).mp me
    obtain rfl := (book.table.carrier i mi _).mp ma
    refine ⟨mi,x,y,j,l,w,⟨b,m⟩,⟨t,n⟩,?_⟩
    intro v pv
    obtain rfl := unique_prefix V.laws pu pv
    rw [sp.eval m,sq.eval n]
    have hv := (valid_prefix hq.1 mi pu).1
    unfold Forcing.kind
    split
    · next z => exact (move_code_iff P fr hv chk).mp (r z)
    next z => exact (move_code_iff P fs hv chk).mp (s z)
  rintro ⟨_,x,y,j,l,w,dp,dq,step⟩
  obtain ⟨u,pu⟩ := prefix_exists V q i
  obtain ⟨k,chk⟩ := labels_total V P.carrier j
  have hs := step u pu
  have hv := (valid_prefix hq.1 mi pu).1
  refine ⟨_,_,_,x,y,_,_,j,k,u,(book.table.conditions i mi _).mpr rfl,
    (book.table.edges i mi _).mpr rfl,(book.table.carrier i mi _).mpr rfl,l,
    sp.at dp,sq.at dq,w,chk,pu,?_,?_⟩
  · intro z
    rw [show Forcing.kind V.toSets Z i = .random from ite_eq_left z] at hs
    exact (move_code_iff P fr hv chk).mpr hs
  intro z
  rw [show Forcing.kind V.toSets Z i = .star from ite_eq_right z] at hs
  exact (move_code_iff P fs hv chk).mpr hs

theorem MadeMove.before (move : MadeMove D₀ book h p r i)
    (hr : D₀.order.valid r) (hs : D₀.order.valid s)
    (a : Forcing.Prefix V.toSets r k u) (b : Forcing.Prefix V.toSets s k u)
    (mk : V.mem k J) (ik : V.mem i k) : MadeMove D₀ book h p s i := by
  obtain ⟨mi,x,y,j,l,w,dp,dr,step⟩ := move
  have sr : Supported V J r := hr.1.1
  have ss : Supported V J s := hs.1.1
  have m := (before_cut a b ik _).mp (sr.at dr)
  refine ⟨mi,x,y,j,l,w,dp,⟨_,m⟩,?_⟩
  intro v pv
  rw [ss.eval m]
  exact step v (common_prefix b a ((ord_mem D₀.ord mk).1 _ ik) pv)

end
end IU11121.Spectra.FreshRows
