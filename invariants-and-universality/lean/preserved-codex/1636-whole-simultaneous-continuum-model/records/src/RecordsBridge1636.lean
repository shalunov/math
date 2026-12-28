import RecordsAxis1636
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
namespace Records
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}
open Stitch
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion
variable {c' : Character s'.K D'} {u' : Coding s' c' X}

structure Carries (s : Cosets.Layer G) (c : Character s.K D')
    (t : Cosets.Layer H) (d : Character t.K D') (q : Arrow G H) : Prop where
  injective : Function.Injective q.val
  product : ∀ x y, q.val (s.br x y) = t.br (q.val x) (q.val y)
  reflects : ∀ x, t.K (q.val x) ↔ s.K x
  character : ∀ x, d.val (q.val x) = c.val x

namespace Bundle
variable (C : Bundle V m' I) (proofs : ∀ i, V.mem i I → Pass D' m' L E i)
    (valid : V.mem r I) (d' : Displays u' m' r)
include valid proofs

theorem central_iff (x : Point G) : C.zone (C.includeAt d' x) ↔ s'.K x := by
  constructor
  · intro b
    have e := b r valid
    rwa [C.here valid d',u'.region_iff] at e
  intro b i e
  by_cases q : i=r
  · subst i
    rw [C.here valid d',u'.region_iff]
    exact b
  rw [C.elsewhere d' e q,C.one e]
  exact (proofs _ e).2.2.2.1.1

theorem on_axis (op : Operator D' I) (x : Point G) :
    (C.character proofs op).val (C.includeAt d' x) = c'.val x := by
  change op.apply (C.entry D' (C.includeAt d' x)) = _
  have e (i) (b : V.mem i I) (f : i ≠ r) : C.entry D' (C.includeAt d' x) i = 1 := by
    unfold entry
    rw [C.elsewhere d' b f]
    exact C.entry_one proofs b
  rw [op.single (C.entryInt _ _) valid e]
  apply Point.ext
  rw [C.entry_v proofs valid,C.here valid d',u'.value]

theorem carries (op : Operator D' I) :
    Carries s' c' (C.layer proofs) (C.character proofs op) (C.inject d') := by
  refine ⟨?_,?_,C.central_iff proofs valid d',C.on_axis proofs valid d' op⟩
  · intro x y b
    change C.includeAt d' x = C.includeAt d' y at b
    have f := congrArg (fun z => C.get z r) b
    rw [C.here valid d',C.here valid d'] at f
    exact (u'.back x).symm.trans ((congrArg u'.get f).trans (u'.back y))
  intro x y
  change C.includeAt d' (s'.br x y) = C.product (C.includeAt d' x) (C.includeAt d' y)
  apply C.ext
  intro i b
  by_cases h : i=r
  · subst i
    rw [C.atProd valid,C.here valid d',C.here valid d',C.here valid d',d'.mul]
  rw [C.atProd b,C.elsewhere d' b h,C.elsewhere d' b h,C.elsewhere d' b h,←C.atProd b]
  exact congrArg (fun z => C.get z i) ((C.layer proofs).zero 1).symm
end Bundle
end Records
end Interval
end IU1636.Relative
