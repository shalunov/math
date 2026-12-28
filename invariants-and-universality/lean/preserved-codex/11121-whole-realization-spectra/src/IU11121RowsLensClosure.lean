import IU11121RowsCompactLens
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

theorem positive_lens_image (std : StandardApp V) (P : Data V L Z b c g μ) (Q : Data V J X b' c' g' ν)
    (ln : Lens V L Z J X h p) (cnt : V.AtMost J V.omega)
    (cl : ProductClosed V Z c S) (pos : IU11121.Positive V.toSets b μ S) :
    ∃ B, IU11121.Positive V.toSets b' ν B ∧ ProductClosed V X c' B ∧ LensImage V X p S B := by
  obtain ⟨A,im⟩ := lens_image std X p S
  have ax : V.sub A X := fun _ m => ((im _).mp m).1
  obtain ⟨B,mb,cb,read,le⟩ := closure_bound std Q cnt ax (P.cut pos.1) (by
    intro K U fin nb
    obtain ⟨D,md,pre,eq,_⟩ := ln.law_readout P Q (Q.field (nb.field Q ax fin))
    rw [← eq]
    apply P.mono pos.1 md
    intro w mw
    have wz := P.sub pos.1 _ mw
    exact (pre _).mpr ⟨wz,(nb.control ax).1 _ ((im _).mpr ⟨(ln.mp.2 _ wz).1,w,mw,rfl⟩)⟩)
  have sz := P.sub pos.1
  refine ⟨B,⟨mb,fun e => pos.2 (empty_bound (by rwa [e] at le))⟩,cb,?_⟩
  intro x
  constructor
  · intro m
    obtain ⟨mx,near⟩ := (read _).mp m
    obtain ⟨w,mw,adh,eq⟩ := compact_lens std P.alg.1 sz cnt ln.mh (x:=x) (by
      intro K fin
      obtain ⟨u,mu,eq⟩ := near _ fin
      obtain ⟨_,t,mt,rfl⟩ := (im _).mp mu
      exact ⟨t,mt,fun i mi => (ln.view t (sz _ mt) i (fin.1 _ mi)).symm.trans (eq _ mi)⟩)
    exact ⟨mx,w,(cl.adhesion P _).mpr ⟨mw,adh⟩,V.map_ext
      ((Q.alg.1 _).mp (ln.mp.2 _ mw).1) ((Q.alg.1 _).mp mx) fun i mi =>
        (ln.view _ mw i mi).trans (eq _ mi)⟩
  exact fun hit => read.contains ax _ ((im _).mpr hit)

theorem LensImage.read_new {ι : V.obj → W.obj} {Z' : W.obj}
    (im : LensImage V X p S B) (std : StandardApp W) (bc : BaseChange V W ι)
    (sz : V.sub S Z) (sp : Space V L Z) (sp' : Space W (ι L) Z')
    (sx : Space V J X) (ln : Lens V L Z J X h p) (cnt : V.AtMost J V.omega)
    (near : Adherent W (ι J) (ι B) x₁) :
    ∃ w, W.mem w Z' ∧ Adherent W (ι L) (ι S) w ∧
      ∀ i, W.mem i (ι J) → W.app w (W.app (ι h) i) = W.app x₁ i := by
  have ct := bc.bound cnt
  rw [bc.omega] at ct
  apply compact_lens std sp' (bc.bit_space sp sp' sz) ct (bc.map ln.mh)
  intro K fin
  obtain ⟨u,mu,eq⟩ := near K fin
  obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp mu
  obtain ⟨m,w,mw,rfl⟩ := (im _).mp mx
  refine ⟨_,(bc.mem _ _).mpr mw,?_⟩
  intro j mj
  obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp (fin.1 _ mj)
  rw [← eq _ mj,bc.app ln.mh mi,bc.app ((sp _).mp (sz _ mw)) (ln.mh.2 _ mi).1,
    bc.app ((sx _).mp m) mi,ln.view _ (sz _ mw) i mi]

end
end IU11121.Spectra.FreshRows
