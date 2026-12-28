import IU11121RowsSmallColumn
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

theorem tree_renew_name [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (P : Presentation (d.stages i).forcing)
    (cal : StageCalibration P κ (d.stages i).carrier (d.stages i).relation x y)
    (hp : d.order.valid p) (dp : Dom V.toSets p i) (pr : Forcing.Prefix V.toSets p i u)
    (dense : DenseBelow d.order p D) (col : ProjectedColumn V D i T)
    (mj : V.mem j V.omega)
    (can : ∀ G (g : Generic (d.stages i).forcing G), u ∈ G →
      CanMove (extension P g) κ (g.name x) (g.name y)
        (g.name (d.stages i).carrier) (g.name (V.app p i)) (check P g j)) :
    ∃ q, ∀ G (g : Generic (d.stages i).forcing G), u ∈ G →
      ReadingMove (extension P g) κ (g.name x) (g.name y)
        (g.name (d.stages i).carrier) (g.name (V.app p i)) (g.name q)
          (check P g j) (g.name T) := by
  obtain ⟨a,ha⟩ := labels_total V P.carrier j
  let e := push x (push y (push (d.stages i).carrier (push (V.app p i) (push a (V.env T)))))
  have ex (G) (g : Generic (d.stages i).forcing G) (ug : u ∈ G) :
      ∃ q, ReadingMove (extension P g) κ (g.name x) (g.name y) (g.name (d.stages i).carrier)
        (g.name (V.app p i)) q (g.name a) (g.name T) := by
    have good := cal G g
    have den := projected_density mi P hp dp pr dense col g ug good
    have c := (good.2.1 (g.name (V.app p i))).mp ((valid_prefix hp.1 mi pr).2 dp _ g ug)
    rw [← check_eq P g ha]
    exact choose_move (normalized P g) good.1 good.2.1 c den
      ((ground_change P g).nat _ |>.mpr mj) (can G g ug)
  obtain ⟨q,h⟩ := supply_name P u
    (UniversalCode.readingMoveC κ 1 2 3 4 0 5 6) e ex
  refine ⟨q,?_⟩
  intro G g m
  rw [check_eq P g ha]
  exact h G g m

def LocalRead (P : Presentation O) (κ : Measured.Kind) (u x y q T : V.obj) :=
  ∀ G (g : Generic O G), u ∈ G →
    TreeReads (extension P g) κ (g.name x) (g.name y) (g.name q) (g.name T)

def ReadFormula (κ : Measured.Kind) (φ : Formula) :=
  ∀ M : ZFCModel.{0}, StandardApp M → ∀ s, φ.holds M.mem s ↔
    TreeReads M κ (s 0) (s 1) (s 2) (s 3)

def ReadCode (V : ZFCModel.{0}) (φ : Formula) (E u x y q T : V.obj) :=
  Interpret V E (push x (push y (push q (V.env T)))) (stableSentence φ) u

theorem read_code_iff [Countable V.obj] (P : Presentation O) (code : ReadFormula κ φ)
    (hu : O.valid u) : ReadCode V φ P.edges u x y q T ↔ LocalRead P κ u x y q T := by
  unfold ReadCode
  rw [always_iff P hu]
  exact forall_congr' fun _ => forall_congr' fun g => forall_congr' fun _ =>
    code _ (normalized P g) (g.name ∘ push x (push y (push q (V.env T))))

end
end IU11121.Spectra.FreshRows
