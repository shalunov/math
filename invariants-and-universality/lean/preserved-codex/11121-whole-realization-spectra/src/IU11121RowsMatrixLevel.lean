import IU11121RowsMatrixWitness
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

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

theorem node_in_matrix (sc : Scale V.toSets Φ N)
    (h : BaseChange V W ι) {F Y₁ : W.obj} (mf : W.Map F W.omega Y₁)
    (nt : Node V.toSets κ N t i) (ns : Node V.toSets κ N s k)
    (tf : W.sub (ι t) F) (sf : W.sub (ι s) F)
    (ik : V.mem i k) {y : V.obj} (eq : W.app F (ι i) = ι y) :
    V.sub t s ∧ V.atPair s i y := by
  have sm := node_map sc ns
  have tm := node_map sc nt
  have value : ∀ j, V.mem j k → W.app F (ι j) = ι (V.app s j) :=
    fun j mj => map_at mf (sf _ ((h.edge _ _ _).mpr (sm.2 _ mj).2))
  constructor
  · intro z mz
    obtain ⟨j,mj,rfl⟩ := tm.1 _ mz
    have e := map_at mf (tf _ ((h.edge _ _ _).mpr (tm.2 _ mj).2))
    rw [h.inject (e.symm.trans (value _ ((ord_mem V.omega_ord ns.1).1 _ ik _ mj)))]
    exact (sm.2 _ ((ord_mem V.omega_ord ns.1).1 _ ik _ mj)).2
  rw [h.inject (eq.symm.trans (value _ ik))]
  exact (sm.2 _ ik).2

theorem BaseChange.cell_up (h : BaseChange V W ι)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r) (mt : V.mem t T)
    (c : InternalTree.Cell V.toSets p t i n g Q) :
    InternalTree.Cell W.toSets (ι p) (ι t) (ι i) (ι n) (ι g) (ι Q) := by
  obtain ⟨_,mp⟩ := tr.1
  change W.app (ι p) (ι t) = W.ordered _ _
  change V.app p t = V.ordered i (V.ordered n (V.ordered g Q)) at c
  rw [h.app mp mt,c,h.ordered,h.ordered,h.ordered]

end
end IU11121.Spectra.FreshRows
