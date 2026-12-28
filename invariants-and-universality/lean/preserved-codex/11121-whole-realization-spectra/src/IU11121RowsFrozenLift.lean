import IU11121RowsLensClosure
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

variable {Z' b' c' g' μ' : W.obj}

theorem Frozen.lift (fr : Frozen V J Z H w S D) (bc : BaseChange V W ι)
    (sp : Space V J Z) (sz : V.sub S Z) (mw : V.mem w Z)
    (near : Adherent W (ι J) (ι D) x₁) (cl : Clamp W (ι J) (ι H) (ι w) x₁ y₁) :
    Adherent W (ι J) (ι S) y₁ := by
  intro K fin
  obtain ⟨u,mu,eq⟩ := near K fin
  obtain ⟨t,mt,rfl⟩ := (bc.members _ _).mp mu
  obtain ⟨tz,v,mv,c⟩ := (fr _).mp mt
  have c' := bc.clamp ((sp _).mp mw) ((sp _).mp tz) ((sp _).mp (sz _ mv)) c
  refine ⟨_,(bc.mem _ _).mpr mv,?_⟩
  intro i mi
  have m := fin.1 _ mi
  by_cases h : W.mem i (ι H)
  · exact ((c' _ m).1 h).trans ((cl _ m).1 h).symm
  rw [(c' _ m).2 h,(cl _ m).2 h,eq _ mi]

def SameBits (V : ZFCModel.{0}) (H x y : V.obj) :=
  ∀ i, V.mem i H → V.app x i = V.app y i

def RowView (V : ZFCModel.{0}) (J h w x : V.obj) :=
  ∀ i, V.mem i J → V.app w (V.app h i) = V.app x i

theorem Frozen.read_new (fr : Frozen V L Z H w S D)
    (im : LensImage V X p D B) (std : StandardApp W) (bc : BaseChange V W ι)
    (sp : Space V L Z) (sp' : Space W (ι L) Z') (sx : Space V J X)
    (ln : Lens V L Z J X h p) (cnt : V.AtMost J V.omega)
    (sz : V.sub S Z) (mw : V.mem w Z) (hl : V.sub H L)
    (apart : ∀ i, V.mem i J → ¬V.mem (V.app h i) H)
    (near : Adherent W (ι J) (ι B) x₁) :
    ∃ y, W.mem y Z' ∧ Adherent W (ι L) (ι S) y ∧ SameBits W (ι H) y (ι w) ∧
      RowView W (ι J) (ι h) y x₁ := by
  obtain ⟨u,mu,du,eq⟩ := im.read_new std bc (fun _ m => ((fr _).mp m).1) sp sp' sx ln cnt near
  obtain ⟨y,my,c⟩ := clamp sp' (bc.bit_space sp sp' (S:=Z) (fun _ m => m) _ ((bc.mem _ _).mpr mw)) mu (ι H)
  refine ⟨y,my,fr.lift bc sp sz mw du c,fun i mi => (c _ ((bc.sub _ _).mpr hl _ mi)).1 mi,?_⟩
  intro i mi
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mi
  rw [← eq _ mi,bc.app ln.mh mj]
  exact (c _ ((bc.mem _ _).mpr (ln.mh.2 _ mj).1)).2 fun t => apart j mj ((bc.mem _ _).mp t)

end
end IU11121.Spectra.FreshRows
