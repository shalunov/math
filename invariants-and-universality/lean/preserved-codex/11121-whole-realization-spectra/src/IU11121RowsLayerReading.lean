import IU11121RowsCellReading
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

def CellPanel (V : ZFCModel.{0}) (θ : Formula) (J C E A F H p q i x T : V.obj) :=
  ∃ S L Y u c e a, V.sub S F ∧ V.sub S i ∧ Patterns V A S H L Y ∧
    Forcing.Prefix V.toSets q i u ∧ V.atPair C i c ∧ V.atPair E i e ∧ V.atPair p i a ∧
    PrefixQuery V θ J C E e i u L Y ∧ YesPatterns V c e x a i L Y T

theorem panelD (V : ZFCModel.{0}) (θ : Formula) (J C E A F H p q i x T : Nat) :
    V.D (fun z => CellPanel V θ (z J) (z C) (z E) (z A) (z F) (z H) (z p)
      (z q) (z i) (z x) (z T)) := by
  unfold CellPanel PrefixQuery
  repeat' first | apply yesPatternsD | apply showD | apply patternsD | apply prefixD | apply D.sub |
    apply D.atPair | apply D.atom | apply D.some | apply D.both | apply D.every | apply D.imp

def FinitePanel (V : ZFCModel.{0}) (A F i T : V.obj) :=
  FiniteSet V T ∧ ∀ f, V.mem f T → ∃ S, V.sub S F ∧ V.sub S i ∧ V.Map f S A

theorem LayerRead.panel [Countable V.obj] (read : LayerRead D₀ book A F H q i)
    (code : AboveFormula φ) (mi : V.mem i J) (hp : D₀.order.valid p)
    (dp : Dom V.toSets p i) (x : V.obj) :
    ∃ T, CellPanel V φ J book.conditions book.edges A F H p q i x T := by
  obtain ⟨S,L,Y,u,s,t,tab,pq,r⟩ := read
  let P := book.table.code i mi
  obtain ⟨T,yes⟩ := yes_patterns V P.carrier P.edges x (V.app p i) i L Y
  have sp : Supported V J p := hp.1.1
  exact ⟨T,S,L,Y,u,_,_,_,s,t,tab,pq,(book.table.conditions _ mi _).mpr rfl,
    (book.table.edges _ mi _).mpr rfl,sp.at dp,(prefix_query book code mi).mpr r,yes⟩

theorem cell_panel_read [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ)
    (mi : V.mem i J) (hp : D₀.order.valid p)
    (hd : CellDemand V book.conditions book.edges D₀.presentation.edges f p n i H)
    (key : QueryAt V f n x)
    (panel : CellPanel V φ J book.conditions book.edges A F H p q i x T) :
    FinitePanel V A F i T ∧ ReadsCell D₀ book q p i x T := by
  obtain ⟨S,L,Y,u,c,e,a,s,t,tab,pq,hc,he,ha,r,yes⟩ := panel
  obtain rfl := (book.table.conditions _ mi _).mp hc
  obtain rfl := (book.table.edges _ mi _).mp he
  have sp : Supported V J p := hp.1.1
  rw [← sp.eval ha] at yes
  have sub : V.sub T L := fun _ m => ((yes _).mp m).1
  exact ⟨⟨finite_of_bound (sub_bound sub) tab.1,fun _ m =>
    ⟨S,s,t,tab.2.1 _ (sub _ m)⟩⟩,read_cell mi tab pq ((prefix_query book code mi).mp r) hd hp key yes⟩

end
end IU11121.Spectra.FreshRows
