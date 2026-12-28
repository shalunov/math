import IU11121RowsPatternRenew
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

def PatternTest (V : ZFCModel.{0}) (φ ψ θ : Formula) (Z J C E R S e A h p F : V.obj) :=
  ∀ D, EdgeDense V e p D → ∃ q L Y, V.atPair e q p ∧
    (∀ i, V.mem i F → Marked V φ ψ Z C E R S h p q i) ∧
    Patterns V A F D L Y ∧ ReadCodeFor V θ J C E e q L Y

theorem patternTestD (V : ZFCModel.{0}) (φ ψ θ : Formula) (Z J C E R S e A h p F : Nat) :
    V.D (fun z => PatternTest V φ ψ θ (z Z) (z J) (z C) (z E) (z R)
      (z S) (z e) (z A) (z h) (z p) (z F)) := by
  unfold PatternTest EdgeDense
  repeat' first | apply markedD | apply patternsD | apply readForD | apply D.atPair |
    apply D.atom | apply D.imp | apply D.every | apply D.some | apply D.both

theorem pattern_test_set [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (A h p : V.obj) (sub : V.sub F J) :
    ∃ X, ∀ S, V.mem S X ↔ V.sub S F ∧ CanReadPatterns d book A h p S := by
  obtain ⟨φ,fr⟩ := UniversalCode.moveC .random 0 1 2 3 4 5
  obtain ⟨ψ,fs⟩ := UniversalCode.moveC .star 0 1 2 3 4 5
  obtain ⟨θ,c⟩ := UniversalCode.aboveC 0 1
  have cc : AboveFormula θ := c
  obtain ⟨X,rd⟩ := V.cut (V.power F) (push Z (push J (push book.conditions (push book.edges
    (push book.carriers (push book.scales (push d.presentation.edges (push A (push h (V.env p))))))))))
    (fun z => PatternTest V φ ψ θ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 0))
    (patternTestD V φ ψ θ 1 2 3 4 5 6 7 8 9 10 0)
  refine ⟨X,?_⟩
  intro S
  rw [rd,V.laws.power_spec]
  refine and_congr_right fun ss => ?_
  change PatternTest V φ ψ θ Z J book.conditions book.edges book.carriers book.scales
    d.presentation.edges A h p S ↔ _
  unfold PatternTest CanReadPatterns
  simp only [edge_dense d.presentation,pattern_read_iff book cc,d.presentation.edge]
  refine forall_congr' fun D => imp_congr_right fun _ =>
    exists_congr fun q => exists_congr fun L => exists_congr fun Y => and_congr_right fun qp =>
      and_congr_left fun _ => forall_congr' fun i => imp_congr_right fun m => ?_
  exact marked_iff fr fs book (sub _ (ss _ m)) qp.2.1 qp.1

theorem finite_patterns [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (alph : StemAlphabet V A) (hp : d.order.valid p)
    (fin : FiniteSet V F) (next : ∀ i, V.mem i F → V.mem (V.succ i) J)
    (ready : ∀ i, V.mem i F → ReadyIndex d book h p i) :
    CanReadPatterns d book A h p F := by
  have sub : V.sub F J := fun i m => (ready _ m).choose
  obtain ⟨X,rx⟩ := pattern_test_set d book A h p sub
  apply ((rx F).mp (last_induction d.ord sub fin ?_ ?_)).2
  · exact (rx _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,CanReadPatterns.empty d book A h hp⟩
  intro i t mi st ti mt
  apply (rx _).mpr
  exact ⟨fun _ m => ((V.adjoin_iff _ _ _).mp m).elim (st _) (fun e => e.symm ▸ mi),
    ((rx _).mp mt).2.add_last hp alph (next i mi) (ready i mi) ti⟩

end
end IU11121.Spectra.FreshRows
