import IU11121RowsRunReadback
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

theorem LensImage.project_new (im : LensImage V X p S B) (bc : BaseChange V W ι)
    (sz : V.sub S Z) (sp : Space V L Z) (sx : Space V J X)
    (ln : Lens V L Z J X h p) (near : Adherent W (ι L) (ι S) y₁)
    (view : RowView W (ι J) (ι h) y₁ x₁) : Adherent W (ι J) (ι B) x₁ := by
  intro K fin
  obtain ⟨t,mt,eq⟩ := restrict_map (bc.map ln.mh) fin.1
  obtain ⟨U,ul,fu,hit⟩ := finite_cover_by_map mt fin.2
  obtain ⟨v,mv,ev⟩ := near U ⟨ul,fu⟩
  obtain ⟨w,mw,rfl⟩ := (bc.members _ _).mp mv
  have wz := sz _ mw
  have m := (ln.mp.2 _ wz).1
  refine ⟨_,(bc.mem _ _).mpr ((im _).mpr ⟨m,w,mw,rfl⟩),?_⟩
  intro j mj
  obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp (fin.1 _ mj)
  have b := hit _ mj
  rw [eq _ mj] at b
  rw [← view _ (fin.1 _ mj),← ev _ b,bc.app ln.mh mi,bc.app ((sp _).mp wz) (ln.mh.2 _ mi).1,
    bc.app ((sx _).mp m) mi,ln.view _ wz i mi]

theorem miss_new (std : StandardApp V) (bc : BaseChange V W ι)
    (sc : Scale V.toSets Φ N) (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (sq : V.Product V.omega V.omega J) (law : Data V L Z b c g μ)
    (Q : Data V J X b' c' g' ν) (mh : V.Map h J L) (inj : V.InjOn h J)
    (pos : IU11121.Positive V.toSets b μ C) (cl : ProductClosed V Z c C)
    (avoid : ∀ w x, V.mem w C → V.mem x X → LiveTape V κ N p T x → ¬ RowView V J h w x)
    (near : Adherent W (ι L) (ι C) y₁) (mx : W.Map x₁ (ι J) W.two)
    (view : RowView W (ι J) (ι h) y₁ x₁) : ¬RunsForever W (ι p) (ι T) x₁ := by
  intro hit
  obtain ⟨u,ln⟩ := lens_of Q.alg.1 law.alg.1 mh inj
  obtain ⟨A,_,ca,im⟩ := positive_lens_image std law Q ln (V.omega_square sq) cl pos
  have adh := im.project_new bc (law.sub pos.1) law.alg.1 Q.alg.1 ln near view
  obtain ⟨x,mx,live⟩ := adh.runs_back std bc sc tr sq Q ca mx hit
  obtain ⟨m,w,mw,rfl⟩ := (im _).mp mx
  exact avoid _ _ mw m live fun i mi => (ln.view _ (law.sub pos.1 _ mw) _ mi).symm

end
end IU11121.Spectra.FreshRows
