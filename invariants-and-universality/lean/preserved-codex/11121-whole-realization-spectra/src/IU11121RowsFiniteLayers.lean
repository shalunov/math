import IU11121RowsLayerRenewal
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

def LayerTest (V : ZFCModel.{0}) (φ ψ θ : Formula) (Z J C E R S e A h p F U : V.obj) :=
  ∀ D, EdgeDense V e p D → ∃ q L Y, V.atPair e q p ∧
    (∀ i, V.mem i F → Marked V φ ψ Z C E R S h p q i ∧ ∃ H, V.atPair U i H ∧ LayerQuery V θ J C E A F H q i) ∧
    Patterns V A F D L Y ∧ ReadCodeFor V θ J C E e q L Y

theorem layerTestD (V : ZFCModel.{0}) (φ ψ θ : Formula) (Z J C E R S e A h p F U : Nat) :
    V.D (fun z => LayerTest V φ ψ θ (z Z) (z J) (z C) (z E) (z R)
      (z S) (z e) (z A) (z h) (z p) (z F) (z U)) := by
  unfold LayerTest EdgeDense
  repeat' first | apply layerD | apply markedD | apply patternsD | apply readForD | apply D.atPair |
    apply D.atom | apply D.imp | apply D.every | apply D.some | apply D.both

theorem layer_test_set [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (A h p U : V.obj) (sub : V.sub F J) :
    ∃ X, ∀ S, V.mem S X ↔ V.sub S F ∧ CanReadLayers d book A h p S U := by
  obtain ⟨φ,fr⟩ := UniversalCode.moveC .random 0 1 2 3 4 5
  obtain ⟨ψ,fs⟩ := UniversalCode.moveC .star 0 1 2 3 4 5
  obtain ⟨θ,c⟩ := UniversalCode.aboveC 0 1
  have cc : AboveFormula θ := c
  obtain ⟨X,rd⟩ := V.cut (V.power F) (push Z (push J (push book.conditions (push book.edges
    (push book.carriers (push book.scales (push d.presentation.edges (push A (push h (push p (V.env U)))))))))))
    (fun z => LayerTest V φ ψ θ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 0) (z 11))
    (layerTestD V φ ψ θ 1 2 3 4 5 6 7 8 9 10 0 11)
  refine ⟨X,?_⟩
  intro S
  rw [rd,V.laws.power_spec]
  refine and_congr_right fun ss => ?_
  change LayerTest V φ ψ θ Z J book.conditions book.edges book.carriers book.scales
    d.presentation.edges A h p S U ↔ _
  unfold LayerTest CanReadLayers
  simp only [edge_dense d.presentation,pattern_read_iff book cc,d.presentation.edge]
  refine forall_congr' fun D => imp_congr_right fun _ =>
    exists_congr fun q => exists_congr fun L => exists_congr fun Y => and_congr_right fun qp =>
      and_congr_left fun _ => forall_congr' fun i => imp_congr_right fun m => ?_
  have mi := sub _ (ss _ m)
  rw [marked_iff fr fs book mi qp.2.1 qp.1]
  exact and_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl (layer_query book cc mi))

theorem finite_layers [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (alph : StemAlphabet V A) (hp : d.order.valid p)
    (fin : FiniteSet V F) (next : ∀ i, V.mem i F → V.mem (V.succ i) J)
    (ready : ∀ i, V.mem i F → ReadyIndex d book h p i)
    (asks : ∀ i, V.mem i F → ∃ H, V.atPair R i H ∧ DenseBelow d.order p H) :
    CanReadLayers d book A h p F R := by
  have sub : V.sub F J := fun i m => (ready _ m).choose
  obtain ⟨X,rx⟩ := layer_test_set d book A h p R sub
  apply ((rx F).mp (last_induction d.ord sub fin ?_ ?_)).2
  · refine (rx _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,?_⟩
    intro D dense
    obtain ⟨q,L,Y,qp,_,tab,read⟩ := CanReadPatterns.empty d book A h hp D dense
    exact ⟨q,L,Y,qp,fun _ m => (V.laws.empty_spec _ m).elim,tab,read⟩
  intro i t mi st ti mt
  obtain ⟨H,key,need⟩ := asks i mi
  apply (rx _).mpr
  exact ⟨fun _ m => ((V.adjoin_iff _ _ _).mp m).elim (st _) (fun e => e.symm ▸ mi),
    ((rx _).mp mt).2.add_last hp alph (next i mi) (ready i mi) ti key need⟩

end
end IU11121.Spectra.FreshRows
