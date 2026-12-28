import IU11121RowsFiniteLast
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

def CanDecide (d : MeasuredIteration V Z J) (book : ScaleBook d) (h p F : V.obj) :=
  ∀ D, DenseBelow d.order p D → ∃ q B, Forcing.Refines d.order q p ∧
    (∀ i, V.mem i F → MadeMove d book h p q i) ∧
    V.sub B D ∧ FiniteSet V B ∧ PredenseBelow d.order q B

def EdgeDense (V : ZFCModel.{0}) (e p D : V.obj) :=
  (∀ w, V.mem w D → V.atPair e w p) ∧
    ∀ q, V.atPair e q p → ∃ w, V.mem w D ∧ V.atPair e w q

def EdgeCover (V : ZFCModel.{0}) (e p B : V.obj) :=
  ∀ r, V.atPair e r p → ∃ w z, V.mem w B ∧ V.atPair e z r ∧ V.atPair e z w

theorem edge_dense (P : Presentation O) : EdgeDense V P.edges p D ↔ DenseBelow O p D := by
  unfold EdgeDense DenseBelow
  simp only [P.edge]

theorem edge_cover (P : Presentation O) : EdgeCover V P.edges p B ↔ PredenseBelow O p B := by
  unfold EdgeCover PredenseBelow
  simp only [P.edge]

def MultiTest (V : ZFCModel.{0}) (φ ψ : Formula) (Z C E A S e h p F : V.obj) :=
  ∀ D, EdgeDense V e p D → ∃ q B, V.atPair e q p ∧
    (∀ i, V.mem i F → Marked V φ ψ Z C E A S h p q i) ∧
    V.sub B D ∧ FiniteSet V B ∧ EdgeCover V e q B

theorem multiD (V : ZFCModel.{0}) (φ ψ : Formula) (Z C E A S e h p F : Nat) :
    V.D (fun z => MultiTest V φ ψ (z Z) (z C) (z E) (z A) (z S) (z e)
      (z h) (z p) (z F)) := by
  unfold MultiTest EdgeDense EdgeCover FiniteSet
  repeat' first | apply markedD | apply D.atPair | apply D.sub | apply D.equi |
    apply D.imp | apply D.every | apply D.some | apply D.both | apply D.atom |
    apply liftatom | apply tOmega | apply tIndex

theorem decision_set [Countable V.obj] (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (h p : V.obj) (sub : V.sub F J) :
    ∃ X, ∀ S, V.mem S X ↔ V.sub S F ∧ CanDecide d book h p S := by
  obtain ⟨φ,fr⟩ := UniversalCode.moveC .random 0 1 2 3 4 5
  obtain ⟨ψ,fs⟩ := UniversalCode.moveC .star 0 1 2 3 4 5
  obtain ⟨X,rd⟩ := V.cut (V.power F) (push Z (push book.conditions (push book.edges
    (push book.carriers (push book.scales (push d.presentation.edges (push h (V.env p))))))))
    (fun z => MultiTest V φ ψ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0))
    (multiD V φ ψ 1 2 3 4 5 6 7 8 0)
  refine ⟨X,?_⟩
  intro S
  rw [rd,V.laws.power_spec]
  refine and_congr_right fun ss => ?_
  change MultiTest V φ ψ Z book.conditions book.edges book.carriers book.scales
    d.presentation.edges h p S ↔ _
  unfold MultiTest CanDecide
  simp only [edge_dense d.presentation,edge_cover d.presentation,d.presentation.edge]
  refine forall_congr' fun D => imp_congr_right fun _ =>
    exists_congr fun q => exists_congr fun B => and_congr_right fun qp =>
      and_congr_left fun _ => forall_congr' fun i => imp_congr_right fun m => ?_
  exact marked_iff fr fs book (sub _ (ss _ m)) qp.2.1 qp.1

end
end IU11121.Spectra.FreshRows
