import IU11122FiniteSectionMatrix

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {δ α β : V.obj}

def MassOrder (V : ZFCModel.{0}) (p x y : V.obj) :=
  (p = V.empty → V.sub x y) ∧ (p ≠ V.empty → V.sub y x)

def StripBound (V : ZFCModel.{0}) (η e u v r p : V.obj) :=
  ∃ i j w, V.atPair η u i ∧ Entry V e u v j ∧ RectProduct V i r w ∧ MassOrder V p j w

theorem dMassOrder (V : ZFCModel.{0}) (p x y : Nat) :
    V.D (fun z => MassOrder V (z p) (z x) (z y)) := by
  unfold MassOrder
  unfold Ne
  repeat' first | apply D.sub | apply D.neg | apply D.imp | apply D.both | apply lifteq | apply tIndex | apply tEmpty

theorem dStripBound (V : ZFCModel.{0}) (η e u v r p : Nat) :
    V.D (fun z => StripBound V (z η) (z e) (z u) (z v) (z r) (z p)) := by
  unfold StripBound
  repeat' first | apply dMassOrder | apply dRectProduct | apply dEntry | apply D.atPair | apply D.both | apply D.some

theorem strip_bound_iff (pr : Probability V.toSets S c η) (te : FeeTable V c δ e)
    (mu : V.mem u c) (mv : V.mem v δ) :
    StripBound V η e u v r p ↔
    ∃ w, RectProduct V (V.app η u) r w ∧ MassOrder V p (fee V e u v) w := by
  obtain ⟨_,ma⟩ := pr.2.1
  constructor
  · rintro ⟨i,j,w,ei,ej,h,l⟩
    rw [te.eq ej,map_at ma ei]
    exact ⟨w,h,l⟩
  rintro ⟨w,prod,le⟩
  exact ⟨_,_,_,(ma.2 _ mu).2,te.entry mu mv,prod,le⟩

theorem combine_bounds (pr : Probability V.toSets S c η) (te : FeeTable V c δ e)
    (lin : FeeLinear V c δ e) (mu : V.mem u c) (mv : V.mem v c) (mw : V.mem w c)
    (mt : V.mem t δ) (cr : Cut V.toSets r) (sp : Splits V u v w)
    (bu : StripBound V η e u t r p) (bv : StripBound V η e v t r p) :
    StripBound V η e w t r p := by
  obtain ⟨i,di,ai,bi⟩ := (strip_bound_iff pr te mu mt).mp bu
  obtain ⟨j,dj,aj,bj⟩ := (strip_bound_iff pr te mv mt).mp bv
  obtain ⟨k,dk⟩ := rect_set (V.app η w) r
  have cut := pr.2.2.1
  have cu := cut _ mu
  have cv := cut _ mv
  have cw := cut _ mw
  have ds := rect_add cr cu cv cw (rect_flip cu cr di) (rect_flip cv cr dj) (rect_flip cw cr dk)
    (pr.2.2.2.2.2.1 _ _ _ mu mv sp.1 sp.2)
  have es := lin.added te mu mv mw mt sp
  have ci := rect_cut cu cr di
  have cj := rect_cut cv cr dj
  have ck := rect_cut cw cr dk
  exact (strip_bound_iff pr te mw mt).mpr ⟨_,dk,fun h =>
    add_mono (te.cut mu mt) (te.cut mv mt) (te.cut mw mt) ci cj ck es ds (ai h) (aj h),
    fun h => add_mono ci cj ck (te.cut mu mt) (te.cut mv mt) (te.cut mw mt) ds es (bi h) (bj h)⟩

end
end IU11122
