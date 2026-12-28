import RecordsVectors1636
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

theorem plusDF (V : ZFCModel.{0}) (m : SortKind) : Equations.Ternary V (plus V m) :=
  fun i x y => (fieldDF _ true (fieldDF _ true i)).ev ((DF.const _ _).ordered (x.ordered y))
theorem brDF (V : ZFCModel.{0}) (m : SortKind) : Equations.Ternary V (br V m) :=
  fun i x y => (fieldDF _ true (fieldDF _ true i)).ev ((DF.const _ _).ordered (x.ordered y))
theorem invDF (V : ZFCModel.{0}) (m : SortKind) :
    Equations.Ternary V (fun i x _ => inv V m i x) :=
  fun i x _ => (fieldDF _ true (fieldDF _ true i)).ev ((DF.const _ _).ordered (x.ordered x))
theorem unitDF (V : ZFCModel.{0}) : InternalFn V (O V) :=
  fun i => fieldDF _ false (fieldDF _ true i)

structure Bundle (V : ZFCModel.{0}) (m : SortKind) (I : V.obj) where
  H : GroupCode V
  domain : ProductDomain V I H.carrier
  tables : ∀ i, V.mem i I → TableTest V m i
  unit : ∀ i, V.mem i I → V.ev H.id i = O V i
  times : ∀ i, V.mem i I → ∀ x y : Point H,
    V.ev (x*y).v i = plus V m i (V.ev x.v i) (V.ev y.v i)
  inverse : ∀ i, V.mem i I → ∀ x : Point H, V.ev (x⁻¹).v i = inv V m i (V.ev x.v i)

theorem bundle_of (d : ProductDomain V I X) (l : ∀ i, V.mem i I → TableTest V m' i) :
    Nonempty (Bundle V m' I) := by
  let p := combine V I (plus V m')
  let n := combine V I (fun i x _ => inv V m' i x)
  let o := vec V I (O V)
  have a : OnSet V X p := by
    intro x y h k
    exact d.build (col (plusDF V m') x y) (fun i e =>
      ((l i e).2.1 _ _ (d.atSlot h e) (d.atSlot k e)).1)
  have b (x) (h : V.mem x X) : V.mem (n x x) X :=
    d.build (col (α:=fun i x _ => inv V m' i x) (invDF V m') x x) (fun i e =>
      ((l i e).2.1 _ _ (d.atSlot h e) (d.atSlot h e)).2.1)
  have c : V.mem o X := d.build (unitDF V) (fun i e => (l i e).1)
  have e (i) (r : V.mem i I) : V.ev o i = O V i := valueAt (unitDF V) r
  have f (i) (r : V.mem i I) (x y) : V.ev (p x y) i = plus V m' i (V.ev x i) (V.ev y i) :=
    combine_at (plusDF V m') r _ _
  have g (i) (r : V.mem i I) (x) : V.ev (n x x) i = inv V m' i (V.ev x i) :=
    combine_at (α:=fun i x _ => inv V m' i x) (invDF V m') r x x
  have u : Data V X o p (fun x => n x x) := by
    refine ⟨combineDF (plusDF _ _) _,fun h => combineDF (α:=fun i x _ => inv V m' i x) (invDF _ _) _ h h,a,b,c,?_,?_,?_⟩
    · intro x y z h k j
      apply d.ext (a (a h k) j) (a h (a k j))
      intro i r
      rw [f _ r,f _ r,f _ r,f _ r]
      exact (l _ r).2.2.2 _ _ _ (d.atSlot h r) (d.atSlot k r) (d.atSlot j r)
    · intro x h
      apply d.ext (a c h) h
      intro i r
      rw [f _ r,e _ r]
      exact ((l _ r).2.2.1 _ (d.atSlot h r)).1
    intro x h
    apply d.ext (a (b _ h) h) c
    intro i r
    rw [f _ r,g _ r,e _ r]
    exact ((l _ r).2.2.1 _ (d.atSlot h r)).2
  obtain ⟨G,rfl,q,m,w⟩ := u.group
  exact ⟨G,d,l,fun i r => q.symm ▸ e i r,
    fun i r x y => (congrArg (fun t => V.ev t i) (m _ _ x.mem y.mem)).trans (f i r _ _),
    fun i r x => (congrArg (fun t => V.ev t i) (w _ x.mem)).trans (g i r _)⟩
end Records
end Interval
end IU1636.Relative
