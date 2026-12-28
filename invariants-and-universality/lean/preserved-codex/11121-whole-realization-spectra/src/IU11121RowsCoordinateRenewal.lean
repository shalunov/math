import IU11121RowsLocalRead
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

def CoordinateReady (P : Presentation O) (κ : Measured.Kind)
    (u x y car p j : V.obj) :=
  ∀ G (g : Generic O G), u ∈ G →
    CanMove (extension P g) κ (g.name x) (g.name y)
      (g.name car) (g.name p) (check P g j)

def CoordinateMove (P : Presentation O) (κ : Measured.Kind)
    (u x y car p q j : V.obj) :=
  ∀ G (g : Generic O G), u ∈ G →
    TreeMove (extension P g) κ (g.name x) (g.name y)
      (g.name car) (g.name p) (g.name q) (check P g j)

/-- Renew one protected tree coordinate while leaving its prefix unchanged.
The dense prefix alternatives each give a finite set of full conditions
from the prescribed dense set, read by finite parts of the renewed tree. -/
theorem coordinate_renewal [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (P : Presentation (d.stages i).forcing)
    (cal : StageCalibration P κ (d.stages i).carrier (d.stages i).relation x y)
    (hp : d.order.valid p) (dp : Dom V.toSets p i) (pr : Forcing.Prefix V.toSets p i u)
    (dense : DenseBelow d.order p D) (mj : V.mem j V.omega)
    (can : CoordinateReady P κ u x y (d.stages i).carrier (V.app p i) j) :
    ∃ q, Forcing.Refines d.order q p ∧ Forcing.Prefix V.toSets q i u ∧
      CoordinateMove P κ u x y (d.stages i).carrier (V.app p i) (V.app q i) j ∧
      ∃ A, DenseBelow (d.stages i).forcing u A ∧ ∀ v, V.mem v A →
        ∃ B U, V.sub B D ∧ FiniteSet V B ∧ ProjectedColumn V B i U ∧
          LocalRead P κ v x y (V.app q i) U := by
  have valid (w) (mw : V.mem w D) := (dense.1 _ mw).1
  obtain ⟨T,col⟩ := projected_column d mi P valid
  obtain ⟨a,ev⟩ := tree_renew_name d mi P cal hp dp pr dense col mj can
  have good (G) (g : Generic (d.stages i).forcing G) (m : u ∈ G) :=
    (ev _ g m).1.valid (((ground_change P g).nat _).mpr mj)
  obtain ⟨q,qp,_,pre,eq⟩ := update_coordinate (x:=a) hp mi pr (by
    intro G g m
    exact ((cal _ g).2.1 (g.name a)).mpr (good _ g m)) (by
    intro _ G g m
    have h := cal G g
    have c := (h.2.1 (g.name (V.app p i))).mp ((valid_prefix hp.1 mi pr).2 dp _ g m)
    exact (edge_equiv (extension P g) _ _ _).mpr
      ((h.2.2 _ _).mpr ⟨good G g m,c,(ev G g m).1.1⟩))
  refine ⟨q,qp,pre,?_,restrict_reads d mi P valid col ?_⟩
  · intro G g m
    rw [eq G g m]
    exact (ev G g m).1
  intro G g m
  rw [eq G g m]
  exact (ev G g m).2

end
end IU11121.Spectra.FreshRows
