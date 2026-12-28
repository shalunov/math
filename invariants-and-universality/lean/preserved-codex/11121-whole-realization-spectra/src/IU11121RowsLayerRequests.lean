import IU11121RowsFiniteLayers
import IU11121RowsScheduledSequence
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

def AsksFor (V : ZFCModel.{0}) (R p n i H : V.obj) :=
  ∃ a b, a = V.ordered p n ∧ b = V.ordered a i ∧ V.atPair R b H

def Requirements (d : MeasuredIteration V Z J) (R : V.obj) :=
  ∀ p n i, d.order.valid p → V.mem n V.omega → V.mem i J → Dom V.toSets p i →
    ∃ H, AsksFor V R p n i H ∧ DenseBelow d.order p H

theorem Requirements.table (req : Requirements D₀ R) (hp : D₀.order.valid p)
    (mn : V.mem n V.omega) (sf : ∀ i, V.mem i F → Dom V.toSets p i) :
    ∃ U, (∀ i, V.mem i F → ∃ H, V.atPair U i H ∧ DenseBelow D₀.order p H) ∧
      ∀ i H, V.atPair U i H → AsksFor V R p n i H := by
  obtain ⟨T,h⟩ := V.relate F (V.power D₀.presentation.carrier)
    (push R (push p (push n (V.env D₀.presentation.edges))))
    (fun z => AsksFor V (z 2) (z 3) (z 4) (z 0) (z 1) ∧ EdgeDense V (z 5) (z 3) (z 1))
    (by unfold AsksFor EdgeDense; repeat' first | apply D.orderedEq | apply D.both | apply D.some | apply D.atPair | apply D.atom | apply D.imp | apply D.every)
  have supp : Supported V J p := hp.1.1
  obtain ⟨U,m,rd⟩ := select h (by
    intro i mi
    obtain ⟨H,k,d⟩ := req p n i hp mn (supp.dom (sf i mi)) (sf i mi)
    exact ⟨H,(V.laws.power_spec _ _).mpr (fun _ mh =>
      (D₀.presentation.valid _).mpr (d.1 _ mh).1),k,(edge_dense D₀.presentation).mpr d⟩)
  refine ⟨U,fun _ mi => ⟨_,(m.2 _ mi).2,(edge_dense D₀.presentation).mp (rd _ mi).2⟩,?_⟩
  intro i H u
  rw [← map_at m u]
  exact (rd i (pair_domain m u).1).1

theorem PatternRead.predense (pat : Patterns V A F D L Y) (read : PatternRead D₀ book p L Y) :
    ∃ B, V.sub B D ∧ FiniteSet V B ∧ PredenseBelow D₀.order p B := by
  obtain ⟨B,s,f,h⟩ := finite_cover_by_map pat.2.2.1 pat.1
  refine ⟨B,s,f,?_⟩
  intro r rp
  obtain ⟨t,a,w,tr,ma,k,_,tw⟩ := read r rp
  exact ⟨w,t,map_at pat.2.2.1 k ▸ h a ma,tr,tw⟩

def Supplement (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (A R X n f y : V.obj) :=
  ∃ p F h a S B D L Y, y = stageRecord V p F h a S B ∧ V.atPair X n D ∧
    Patterns V A F D L Y ∧ PatternRead d book p L Y ∧
    ∀ l p' F' h' a' S' B', V.atPair f l (stageRecord V p' F' h' a' S' B') →
      n = V.succ l → ∀ i, V.mem i F → ∃ H, AsksFor V R p' n i H ∧ LayerRead d book A F H p i

end
end IU11121.Spectra.FreshRows
