import IU11121RowsLayerReading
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

structure ReadRun (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (r X A R f g : V.obj) : Prop where
  listing : V.Map g V.omega d.presentation.carrier
  records : Records d book r X f g
  schedule : Schedule d book r X V.omega f
  full : ∀ n, V.mem n V.omega → ∀ p F h a S B, V.atPair f n (stageRecord V p F h a S B) →
    ∃ D L Y, V.atPair X n D ∧ Patterns V A F D L Y ∧ PatternRead d book p L Y
  probes : ∀ l, V.mem l V.omega → ∀ q F h a S B,
    V.atPair f (V.succ l) (stageRecord V q F h a S B) → ∀ i, V.mem i F →
    ∀ x, QueryAt V R (V.succ l) x →
      ∃ T, FinitePanel V A F i T ∧ ReadsCell d book q (V.app g l) i x T

theorem read_run [Countable V.obj] (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (alph : StemAlphabet V A) (clock : CellClock V C R)
    (next : ∀ i, V.mem i J → V.mem (V.succ i) J) (hr : d.order.valid r)
    (mx : V.Map X V.omega Y) (dense : ∀ n, V.mem n V.omega →
      DenseBelow d.order r (V.app X n)) :
    ∃ f g, ReadRun d book r X A R f g := by
  obtain ⟨U,req⟩ := cell_requirements book clock
  obtain ⟨f,sc⟩ := layer_sequence d book alph req.1 next hr mx dense
  obtain ⟨g,mg,re⟩ := sc.1.sequence
  refine ⟨f,g,mg,re,sc.1,?_,?_⟩
  · intro n mn p F h a S B m
    obtain ⟨D,L,Y,k,pat,rd,_⟩ := sc.read (sc.1.read m)
    exact ⟨D,L,Y,k,pat,rd⟩
  intro l ml q F h a S B m i mi x key
  have e := sc.1.read m
  obtain ⟨_,_,_,_,_,b⟩ := re l ml
  obtain ⟨_,_,_,_,_,_,probe⟩ := sc.read e
  obtain ⟨H,k,layer⟩ := probe _ _ _ _ _ _ _ b.entry rfl i mi
  obtain ⟨j,_,_,_,_,_,dp,_⟩ := ((e.prior _ _ _ _ _ _ _
    ((V.mem_succ _ _).mpr (.inr rfl)) b.entry).2 rfl).2 i mi
  obtain ⟨φ,c⟩ := UniversalCode.aboveC 0 1
  obtain ⟨T,pan⟩ := layer.panel (φ:=φ) c j b.root.1 dp x
  exact ⟨T,cell_panel_read book c j b.root.1 (req.2 _ _ _ _ k) key pan⟩

theorem ReadRun.fuses [Countable V.obj] (read : ReadRun D₀ book r X A R f g) :
    ∃ s, Forcing.Refines D₀.order s r ∧
      (∀ i, Dom V.toSets s i ↔ ∃ n : Iℕ V, Dom V.toSets (V.app g n.val) i) ∧
      ∀ n : Iℕ V, Forcing.Refines D₀.order s (V.app g n.val) := by
  obtain ⟨s,_,supp,below⟩ := iteration_fusion (read.records.run read.schedule read.listing)
  obtain ⟨_,_,_,_,_,e⟩ := read.records _ (0 : Iℕ V).num
  exact ⟨s,(below 0).trans e.root,supp,below⟩

end
end IU11121.Spectra.FreshRows
