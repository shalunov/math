import RecordsSum1636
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

structure Operator (G : GroupCode V) (I : V.obj) where
  C : Stitch.Power G I
  sum : Arrow C.H G
  axis : ∀ i, V.mem i I → ∀ x, Axis C i x → sum.val x = C.get x i

theorem operator (a : Abelian G) (d : Divisible G) (I : V.obj) :
    Nonempty (Operator G I) := by
  obtain ⟨C⟩ := make_power G I
  obtain ⟨J,b,h,m⟩ := internal_maximal I (consistentDP C) (empty C)
    (fun _ l r => union C l (fun _ v => (r _ v).2))
  have r : V.sub I J := by
    intro i u
    by_contra e
    apply e
    apply m (join V J (V.singleton i)) _ (extend C a u e h)
      (fun _ t => (join_iff ..).mpr (.inl t))
    · exact (join_iff ..).mpr (.inr ((V.singleton_iff_mem _ _).mpr rfl))
    intro x t
    rw [join_iff,V.singleton_iff_mem] at t
    rcases t with w|rfl
    · exact b x w
    exact u
  obtain ⟨f,p,w⟩ := extend_graph (swap C a) a d (hullDF C J) (plane C J) h
  refine ⟨C,Arrow.ofMap p,fun i e x t => Point.ext ?_⟩
  exact (ev_map p.1 x.mem).symm.trans (w _ _ (Closure.seed ⟨_,r _ e,t,rfl⟩))

def Internal (φ : V.obj → Point G) := InternalFn V (fun i => (φ i).v)

namespace Operator
variable (o' : Operator G I) {φ ψ : V.obj → Point G}

def tuple (φ : V.obj → Point G) : Point o'.C.H :=
  Point.read o'.C.H (vec V I (fun i => (φ i).v))
def apply (φ : V.obj → Point G) := o'.sum.val (o'.tuple φ)

theorem val (d : Internal φ) (a : V.mem i I) : o'.C.get (o'.tuple φ) i = φ i := by
  let x : Point o'.C.H := ⟨_,(o'.C.carrier _).mpr
    (vector (α:=fun i => (φ i).v) d (fun _ _ => Point.mem _))⟩
  have u : o'.tuple φ = x := Point.read_v x
  rw [u]
  apply Point.ext
  rw [Stitch.Power.get,point_v (o'.C.map _) a,ev_map (o'.C.map _) a]
  exact Interval.value (α:=fun i => (φ i).v) d a

theorem df {Φ : 𝒳 → V.obj → Point G} (d : ∀ z, Internal (Φ z))
    (w : DG (bindC (bindC 𝒞)) (fun z => Φ z.1.1 z.2)) :
    DG 𝒞 (fun z => o'.apply (Φ z)) :=
  o'.sum.df (DG.read (vectorsDF (φ:=fun z i => (Φ z i).v) d w.val))

theorem one (d : Internal φ) (h : ∀ i, V.mem i I → φ i = 1) : o'.apply φ = 1 := by
  have u : o'.tuple φ = 1 := o'.C.ext (fun i e => (o'.val d e).trans ((h i e).trans (o'.C.one e).symm))
  rw [apply,u,o'.sum.one]

theorem single (d : Internal φ) (a : V.mem i I) (h : ∀ j, V.mem j I → j ≠ i → φ j = 1) :
    o'.apply φ = φ i :=
  (o'.axis i a _ (fun j b e => (o'.val d b).trans (h j b e))).trans (o'.val d a)

theorem times {χ : V.obj → Point G} (d : Internal φ) (e : Internal ψ) (k : Internal χ)
    (h : ∀ i, V.mem i I → χ i = φ i * ψ i) : o'.apply χ = o'.apply φ * o'.apply ψ := by
  have v : o'.tuple χ = o'.tuple φ * o'.tuple ψ := by
    apply o'.C.ext
    intro i a
    rw [o'.C.times a,o'.val d a,o'.val e a,o'.val k a,h _ a]
  rw [apply,v,o'.sum.times]
  rfl
end Operator
end Records
end Interval
end IU1636.Relative
