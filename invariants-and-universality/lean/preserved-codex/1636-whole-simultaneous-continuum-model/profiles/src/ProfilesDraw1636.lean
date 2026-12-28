import ProfilesPowers1636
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

structure Draw (s : Cosets.Layer G) (c : Character s.K D')
    (t : Cosets.Layer H) (d : Character t.K D') where
  val : Point G → Point H
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G}, DG 𝒞 u → DG 𝒞 (fun z => val (u z))
  member : ∀ x n, t.K (power (val x) n) ↔ s.K (power x n)
  times : ∀ x n, s.K (power x n) → d.val (power (val x) n) = c.val (power x n)
  bracket : ∀ x y, d.val (t.br (val x) (val y)) = c.val (s.br x y)
  comm : ∀ x y, d.val ⁅val x,val y⁆ = c.val ⁅x,y⁆
  separate : ∀ x, ∃ B, Cyclic.Group B ∧ Included t.K B ∧ (∀ y, y ≠ x → B (val y)) ∧
    ∀ n, B (power (val x) n) → s.K (power x n)


namespace Reads
variable {q' : Arrow G H} (reading : Reads s' c' δ f) (e' : Records.Carries s' c' t' d' q')

include reading
theorem mem (x : Point G) : V.mem (V.ev f x.v) (Idx V) := ev_mem reading.map x.mem
theorem distinct {x y : Point G} (h : V.ev f x.v = V.ev f y.v) : x=y :=
  Point.ext (ev_inj reading.map reading.inj x.mem y.mem h)

include reading e'
theorem assigned (x y : Point G) : δ (V.ev f x.v) (V.ev f y.v) =
    paint t' d' (q'.val x) (q'.val y) := by
  have u : unary s' c' x = unary t' d' (q'.val x) := by
    apply ev_ext (vector (α:=sequence s' c' x) (sequenceD _ _ _) (fun _ _ => slot_mem _ _ _))
      (vector (α:=sequence t' d' (q'.val x)) (sequenceD _ _ _) (fun _ _ => slot_mem _ _ _))
    intro i l
    let n : V.N := ⟨i,l⟩
    change V.ev (unary s' c' x) n.val = V.ev (unary t' d' (q'.val x)) n.val
    rw [unary_at,unary_at,←q'.pow,slot,slot,e'.character]
    simp only [zone,e'.reflects]
  have q : q'.val ⁅x,y⁆ = ⁅q'.val x,q'.val y⁆ := by
    simp only [commutatorElement_def,q'.times,q'.inverse]
  rw [reading.color,paint,paint,u,←e'.product,←q,e'.character,e'.character]

theorem compatible (x y : Point G) :
    Fits t' d' δ (V.ev f x.v) (V.ev f y.v) (q'.val x) (q'.val y) :=
  ⟨reading.assigned e' _ _,reading.assigned e' _ _,reading.assigned e' _ _,reading.assigned e' _ _⟩
end Reads
end Profiles
end Interval
end IU1636.Relative
