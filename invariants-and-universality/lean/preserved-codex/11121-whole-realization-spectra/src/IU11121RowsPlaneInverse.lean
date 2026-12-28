import IU11121RowsClipTrace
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def ReadsPair (V : ZFCModel.{0}) (i f r : V.obj) :=
  ∀ x y, V.mem x i → V.mem y i →
    Weave V (V.app f x) (V.app f y) (V.app r (V.ordered x y))

theorem read_pair (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega K)
    (alg : Algebra V V.omega Y c) (joint : Algebra V K X b)
    (lb : Leb V.toSets i B ν) (prod : Product V.toSets i B i B S d)
    (mf : Meas V.toSets i B Y c f) :
    ∃ r, Meas V.toSets S d X b r ∧ ReadsPair V i f r := by
  obtain ⟨t,mt,et⟩ := first_map lb.2.1.1 prod
  obtain ⟨u,mu,eu⟩ := last_axis lb.2.1.1 prod
  obtain ⟨v,mv,ev⟩ := measurable_follow mt mf
  obtain ⟨w,mw,ew⟩ := measurable_follow mu mf
  obtain ⟨r,mr,er⟩ := weave_map std sq alg joint prod.2.1 mv mw
  refine ⟨r,mr,?_⟩
  intro x y mx my
  have m := (prod_mem prod.1).mpr ⟨mx,my⟩
  have a := er _ m
  rw [ev _ m,ew _ m,et _ _ mx my,eu _ _ mx my] at a
  exact a

theorem good_pair (lb : Leb V.toSets i B ν) (prod : Product V.toSets i B i B S d)
    (mf : Meas V.toSets i B Y c f) (mc : Meas V.toSets Y c i B C) :
    ∃ G, V.mem G d ∧ ∀ x y, V.mem x i → V.mem y i →
      (V.atPair G x y ↔ V.app C (V.app f x) = x ∧ V.app C (V.app f y) = y) := by
  obtain ⟨h,mh,eh⟩ := measurable_follow mf mc
  obtain ⟨A,ma,read⟩ := borel_graph lb.1 (interval_standard lb) prod mh
  obtain ⟨t,mt,et⟩ := first_map lb.2.1.1 prod
  obtain ⟨u,mu,eu⟩ := last_axis lb.2.1.1 prod
  obtain ⟨v,mv,ev⟩ := pair_map_meas prod.2.1 prod mt mt
  obtain ⟨w,mw,ew⟩ := pair_map_meas prod.2.1 prod mu mu
  obtain ⟨L,ml,pl⟩ := mv.2 _ ma
  obtain ⟨R,mr,pr⟩ := mw.2 _ ma
  refine ⟨_,inM (sigma_field prod.2.1) ml mr,?_⟩
  intro x y mx my
  have m := (prod_mem prod.1).mpr ⟨mx,my⟩
  change V.mem (V.ordered x y) _ ↔ _
  rw [onM,pl,pr,ev _ m,ew _ m,and_iff_right m,and_iff_right m,et _ _ mx my,eu _ _ mx my]
  exact and_congr ((read x x mx mx).trans (by rw [eh _ mx]))
    ((read y y my my).trans (by rw [eh _ my]))

theorem weave_axes
    (sy : Space V V.omega Y)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    (mx : V.mem x Y) (my : V.mem y Y) (mw : V.mem w X) (ww : Weave V x y w) :
    V.app p w = x ∧ V.app q w = y := by
  exact ⟨V.map_ext (axis_is_stream sy left mw) ((sy _).mp mx)
    (fun _ m => (axis_slot left mw m).trans (ww _ m).1),
    V.map_ext (axis_is_stream sy right mw) ((sy _).mp my)
    (fun _ m => (axis_slot right mw m).trans (ww _ m).2)⟩

end
end IU11121.Spectra.FreshRows
