import IU11121RowsPrefixTop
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

def StageCalibration (P : Presentation O) (κ : Measured.Kind) (A E x y : V.obj) :=
  ∀ G (g : Generic O G), Calibrates (extension P g) κ (g.name A) (g.name E) (g.name x) (g.name y)

theorem choose_scales [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) :
    ∃ (P : Presentation (V:=V) (d.stages i).forcing) (x y : V.obj),
      StageCalibration P (Forcing.kind V.toSets Z i)
        (d.stages i).carrier (d.stages i).relation x y := by
  obtain ⟨P,data⟩ := coordinate_data d mi
  let e := push (d.stages i).carrier (V.env (d.stages i).relation)
  let k := Forcing.kind V.toSets Z i
  have first : UniversalCode (fun M s => ∃ n, Calibrates M k (s 1) (s 2) (s 0) n) :=
    UniversalCode.some (UniversalCode.calibration k 2 3 1 0)
  obtain ⟨x,hx⟩ := supply_name P V.empty first e (fun G g _ => data G g)
  obtain ⟨y,hy⟩ := supply_name P V.empty (UniversalCode.calibration k 2 3 1 0) (push x e)
    (fun G g m => hx G g m)
  exact ⟨P,x,y,fun G g => hy G g (d.generic_top mi g)⟩

end
end IU11121.Spectra.FreshRows
