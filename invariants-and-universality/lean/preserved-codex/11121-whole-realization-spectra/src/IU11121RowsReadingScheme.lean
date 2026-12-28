import IU11121RowsWindowObservation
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

def PanelRow (V : ZFCModel.{0}) (φ : Formula) (J C E e A X S q n F D L Y : V.obj) :=
  V.atPair X n D ∧ V.sub F S ∧ FiniteSet V F ∧ Patterns V A F D L Y ∧
    ReadCodeFor V φ J C E e q L Y

theorem panelRowD (V : ZFCModel.{0}) (φ : Formula) (J C E e A X S q n F D L Y : Nat) :
    V.D (fun z => PanelRow V φ (z J) (z C) (z E) (z e) (z A) (z X) (z S) (z q)
      (z n) (z F) (z D) (z L) (z Y)) := by
  unfold PanelRow FiniteSet
  repeat' first | apply patternsD | apply readForD | apply ZFCModel.D.sub | apply ZFCModel.D.atPair |
    apply ZFCModel.D.equi | apply ZFCModel.D.some | apply ZFCModel.D.both | apply liftatom | apply tIndex | apply tOmega

def Scheme (V : ZFCModel.{0}) (φ : Formula) (J C E e A X S q : V.obj) :=
  V.sub S J ∧ V.AtMost S V.omega ∧
  ∀ n, V.mem n V.omega → ∃ F D L Y, PanelRow V φ J C E e A X S q n F D L Y

theorem schemeD (V : ZFCModel.{0}) (φ : Formula) (J C E e A X S q : Nat) :
    V.D (fun z => Scheme V φ (z J) (z C) (z E) (z e) (z A) (z X) (z S) (z q)) := by
  unfold Scheme
  repeat' first | apply liftatMost | apply panelRowD | apply ZFCModel.D.sub | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.every |
    apply ZFCModel.D.imp | apply liftatom | apply tIndex | apply tOmega

theorem read_scheme [Countable V.obj] (book : ScaleBook D₀) (c : AboveFormula φ)
    (alph : StemAlphabet V A) (next : ∀ i, V.mem i J → V.mem (V.succ i) J)
    (mx : V.Map X V.omega Y) (dense : ∀ n, V.mem n V.omega →
      DenseBelow D₀.order r (V.app X n)) (pr : Forcing.Refines D₀.order p r) :
    ∃ q S, Forcing.Refines D₀.order q p ∧
      Scheme V φ J book.conditions book.edges D₀.presentation.edges A X S q := by
  obtain ⟨B,mb,de⟩ := restrict_sequence D₀.presentation mx dense pr
  obtain ⟨C,R,clock⟩ := cell_clock V
  obtain ⟨f,g,read⟩ := read_run D₀ book alph clock next pr.1 mb (fun n m => (de n m).2)
  obtain ⟨q,qp,_,low⟩ := read.fuses
  obtain ⟨S,sub,sm,sup⟩ := read.schedule.support
  refine ⟨q,S,qp,sub,sm,?_⟩
  intro n mn
  obtain ⟨F,h,a,T,U,e⟩ := read.records n mn
  obtain ⟨D,L,W,xd,pat,rd⟩ := read.full _ mn _ _ _ _ _ _ e.entry
  obtain rfl := map_at mb xd
  refine ⟨_,_,_,_,(mx.2 _ mn).2,
    fun _ m => (sup _).mpr ⟨_,_,_,_,_,_,_,e.entry,e.active _ m⟩,
    e.small,pat.enlarge (de _ mn).1,(pattern_read_iff book c).mpr ?_⟩
  exact fun _ h => rd _ (h.trans (low ⟨n,mn⟩))

theorem generic_scheme [Countable V.obj] (book : ScaleBook D₀) (c : AboveFormula φ)
    (alph : StemAlphabet V A) (next : ∀ i, V.mem i J → V.mem (V.succ i) J)
    (mx : V.Map X V.omega Y) (dense : ∀ n, V.mem n V.omega →
      DenseBelow D₀.order r (V.app X n)) (gen : Generic D₀.order G₀) (gr : r ∈ G₀) :
    ∃ q ∈ G₀, ∃ S, Scheme V φ J book.conditions book.edges D₀.presentation.edges A X S q := by
  obtain ⟨H,rd⟩ := V.cut D₀.presentation.carrier
    (push J (push book.conditions (push book.edges (push D₀.presentation.edges (push A (V.env X))))))
    (fun z => ∃ S, Scheme V φ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) S (z 0))
    (by apply D.some;apply schemeD)
  obtain ⟨q,gq,h⟩ := meet_below (D:=H) gen gr (by
    intro p pr
    obtain ⟨q,S,qp,h⟩ := read_scheme book c alph next mx dense pr
    exact ⟨q,qp,(rd _).mpr ⟨(D₀.presentation.valid _).mpr qp.1,S,h⟩⟩)
  exact ⟨q,gq,((rd _).mp h).2⟩

end
end IU11121.Spectra.FreshRows
