import IU11121SamplerJoin
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- Countable systems of truth constraints. Leaves read one rational
membership bit of either coordinate. A union node names a set of nodes. -/
def Probe (V : ZFCModel.{0}) (i a q : V.obj) (left : Bool) :=
  ∀ x y, V.mem x i → V.mem y i →
    (V.atPair a x y ↔ V.mem q (if left then x else y))

def Combines (V : ZFCModel.{0}) (a j : V.obj) :=
  ∀ t, V.mem t a ↔ ∃ e, V.mem e j ∧ V.mem t e

def Sound (V : ZFCModel.{0}) (i p Q s x y v : V.obj) :=
  (V.mem p s → V.mem p v) ∧
  (∀ a q, V.mem a s → V.mem q Q → Probe V i a q true → (V.mem a v ↔ V.mem q x)) ∧
  (∀ a q, V.mem a s → V.mem q Q → Probe V i a q false → (V.mem a v ↔ V.mem q y)) ∧
  (∀ a d e, V.mem a s → V.mem d s → V.mem e s → Diff V.toSets a d e →
    (V.mem e v ↔ V.mem a v ∧ ¬ V.mem d v)) ∧
  ∀ a j, V.mem a s → V.mem j s → V.sub j s → Combines V a j →
    (V.mem a v ↔ ∃ e, V.mem e j ∧ V.mem e v)

def Determines (V : ZFCModel.{0}) (i p Q s a : V.obj) :=
  V.mem a s ∧ ∀ x y v, V.mem x i → V.mem y i → Sound V i p Q s x y v →
    (V.mem a v ↔ V.atPair a x y)

def Recorded (V : ZFCModel.{0}) (i p Q L ω s a : V.obj) :=
  V.sub s L ∧ V.AtMost s ω ∧ Determines V i p Q s a

theorem dRecorded (V : ZFCModel.{0}) (i p Q L ω s a : Nat) :
    V.D (fun z => Recorded V (z i) (z p) (z Q) (z L) (z ω) (z s) (z a)) := by
  unfold Recorded Determines Sound Probe Combines Diff
  simp only [Bool.false_eq_true, ↓reduceIte]
  sets16410

theorem Sound.shrink (hv : Sound V i p Q s x y v) (sub : V.sub t s) :
    Sound V i p Q t x y v :=
  ⟨fun h => hv.1 (sub _ h),fun a q h => hv.2.1 a q (sub _ h),
    fun a q h => hv.2.2.1 a q (sub _ h),
    fun a d e ha hd he => hv.2.2.2.1 a d e (sub _ ha) (sub _ hd) (sub _ he),
    fun a j ha hj js => hv.2.2.2.2 a j (sub _ ha) (sub _ hj) (fun z hz => sub z (js z hz))⟩

theorem Sound.canonical (pr : ProdSet V.toSets i i p) (hx : V.mem x i) (hy : V.mem y i) (s Q : V.obj) :
    ∃ v, Sound V i p Q s x y v := by
  obtain ⟨v,hv⟩ := V.cut s (push x (V.env y))
    (fun z => V.atPair (z 0) (z 1) (z 2)) (by sets16410)
  have ev (a) (ha : V.mem a s) : V.mem a v ↔ V.atPair a x y :=
    (hv a).trans (and_iff_right ha)
  refine ⟨v,fun h => (ev _ h).mpr ((prod_mem pr).mpr ⟨hx,hy⟩),
    fun a q h _ e => (ev _ h).trans (e x y hx hy),
    fun a q h _ e => (ev _ h).trans (e x y hx hy),
    fun a d e ha hd he df => (ev _ he).trans ((df _).trans
      (and_congr (ev _ ha).symm (not_congr (ev _ hd).symm))),?_⟩
  intro a j ha _ js un
  exact (ev _ ha).trans ((un _).trans (exists_congr fun e => and_congr_right fun he => (ev e (js _ he)).symm))

end
end IU11121.Spectra
