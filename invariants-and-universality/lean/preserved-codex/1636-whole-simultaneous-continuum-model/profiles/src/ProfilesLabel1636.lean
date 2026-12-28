import ProfilesDraw1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Profiles
open IU16410 (Sets GroupCode Point DG)
open scoped Classical commutatorElement
open Cyclic Cosets Exponents Stitch
open Records (Operator Internal)
open Labelled (Tags Decoder tags_low)
variable {G H D' Z' : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {x' y' z' : Point G} {a' b' : Point H} {i' j' : V.N}
variable {s' : Cosets.Layer G} {t' : Cosets.Layer H}
variable {c' : Character s'.K D'} {d' : Character t'.K D'}
variable {δ : V.obj → V.obj → V.obj}
variable {N' : GroupCode V} {s'' : Cosets.Layer Z'} {d'' : Character s''.K D'}

namespace Chosen
variable (u : Chosen t' d' δ) (C : Stitch.Power H (Grid V))
    {q' : Arrow G H} (reading : Reads s' c' δ f) (e' : Records.Carries s' c' t' d' q')

include reading e'
theorem pow_iff (x : Point G) (n : V.N) :
    (C.layer t').K (power (u.gen C (V.ev f x.v)) n) ↔ s'.K (power x n) := by
  rw [u.test_power C (reading.mem x) (reading.assigned e' x x),←q'.pow,e'.reflects]

theorem separate (x : Point G) :
    ∃ B, Cyclic.Group B ∧ Included (C.layer t').K B ∧
      (∀ y : Point G, y ≠ x → B (u.gen C (V.ev f y.v))) ∧
      ∀ n, B (power (u.gen C (V.ev f x.v)) n) → s'.K (power x n) := by
  let i := V.ev f x.v
  have a := reading.mem x
  have b := pair_mem a a
  let p := C.eval b
  refine ⟨_,Arrow.pull p t'.central.sub,fun _ v => v _ b,?_,?_⟩
  · intro y n
    change t'.K (C.get _ (V.ordered i i))
    have w : V.ev f y.v ≠ i := fun t => n (reading.distinct t)
    rw [u.eval C a a,u.zero w w]
    exact t'.central.sub.one
  intro n h
  change t'.K (C.get (power (u.gen C i) n) (V.ordered i i)) at h
  rw [u.power_at C i n _ _ a a,u.atD] at h
  have e := reading.assigned e' x x
  have r := u.diagonal a (q'.val x) e
  have l := (power_eq (read_color (r.symm.trans e)).1 n).1.mp h
  rwa [←q'.pow,e'.reflects] at l

def draw (g : Abelian D') (op : Operator D' (Grid V)) :
    Draw s' c' (C.layer t') (u.character C g op) where
  val x := u.gen C (V.ev f x.v)
  df := fun a => u.genDF C ((DF.const _ f).ev a.val)
  member := u.pow_iff C reading e'
  times := by
    intro x n _
    rw [u.pay_power C (reading.mem x) (reading.assigned e' x x),←q'.pow,e'.character]
  bracket := by
    intro x y
    rw [(preserve (reading.mem x) (reading.mem y) (reading.compatible e' x y) u C g op).1,
      ←e'.product,e'.character]
  comm := by
    intro x y
    have h : q'.val ⁅x,y⁆ = ⁅q'.val x,q'.val y⁆ := by
      simp only [commutatorElement_def,q'.times,q'.inverse]
    rw [(preserve (reading.mem x) (reading.mem y) (reading.compatible e' x y) u C g op).2,←h,e'.character]
  separate := u.separate C reading e'
end Chosen
end Profiles
end Interval
end IU1636.Relative
