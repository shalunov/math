import RecordsEnter1636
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

variable {α : V.obj → V.obj → V.obj → V.obj}

def Vector (V : ZFCModel.{0}) (I x : V.obj) :=
  ∀ i, V.mem i I → V.mem (V.ev x i) (Xs V i)

def ProductDomain (V : ZFCModel.{0}) (I X : V.obj) :=
  ∀ x, V.mem x X ↔ (∃ W, V.Map x I W) ∧ Vector V I x

theorem domain (D : GroupCode V) (q : ∀ i, V.mem i I → V.sub (Xs V i) (world D)) :
    ∃ X, ProductDomain V I X := by
  obtain ⟨Y,m⟩ := V.map_space I (world D)
  obtain ⟨X,e⟩ := V.defineSet Y (Vector V I) (by unfold Vector Xs;cells1634)
  refine ⟨X,fun x => ?_⟩
  rw [e,m]
  constructor
  · exact fun a => ⟨⟨_,a.1⟩,a.2⟩
  rintro ⟨⟨W,w⟩,a⟩
  refine ⟨⟨w.1,fun i b => ⟨?_,(w.2 _ b).2⟩⟩,a⟩
  rw [←ev_map w b]
  exact q i b _ (a i b)

theorem ProductDomain.build (d : ProductDomain V I X) {φ : V.obj → V.obj}
    (f : InternalFn V φ) (b : ∀ i, V.mem i I → V.mem (φ i) (Xs V i)) :
    V.mem (vec V I φ) X := by
  obtain ⟨Y,h,_⟩ := image_family f I
  have l (i) (t : V.mem i I) := (h _).mpr ⟨_,t,rfl⟩
  exact (d _).mpr ⟨⟨_,vector f l⟩,fun i a => by rw [Interval.read f l a];exact b i a⟩

theorem ProductDomain.atSlot (d : ProductDomain V I X) (b : V.mem x X) (e : V.mem i I) :
    V.mem (V.ev x i) (Xs V i) := ((d _).mp b).2 _ e
theorem ProductDomain.map (d : ProductDomain V I X) (b : V.mem x X) :
    ∃ W, V.Map x I W := ((d _).mp b).1
theorem ProductDomain.ext (d : ProductDomain V I X) (a : V.mem x X) (b : V.mem y X)
    (h : ∀ i, V.mem i I → V.ev x i = V.ev y i) : x=y := by
  obtain ⟨_,u⟩ := d.map a
  obtain ⟨_,v⟩ := d.map b
  apply V.laws.ext
  intro t
  constructor
  · intro k
    obtain ⟨i,e,rfl⟩ := u.1 _ k
    rw [←ev_map u e,h i e,ev_map v e]
    exact (v.2 _ e).2
  intro k
  obtain ⟨i,e,rfl⟩ := v.1 _ k
  rw [←ev_map v e,←h i e,ev_map u e]
  exact (u.2 _ e).2

theorem valueAt {φ : V.obj → V.obj} (f : InternalFn V φ) (a : V.mem i I) :
    V.ev (vec V I φ) i = φ i := by
  obtain ⟨Y,h,_⟩ := image_family f I
  exact Interval.read f (fun _ t => (h _).mpr ⟨_,t,rfl⟩) a

def combine (V : ZFCModel.{0}) (I : V.obj) (α : V.obj → V.obj → V.obj → V.obj) (x y : V.obj) :=
  vec V I (fun i => α i (V.ev x i) (V.ev y i))
theorem col (d : Equations.Ternary V α) (x y : V.obj) :
    InternalFn V (fun i => α i (V.ev x i) (V.ev y i)) :=
  fun a => d a ((DF.const _ _).ev a) ((DF.const _ _).ev a)

theorem combineDF (d : Equations.Ternary V α) (I : V.obj) : Binary V (combine V I α) := by
  intro _ _ x y u v
  exact vectorsDF (φ:=fun z i => α i (V.ev (x z) i) (V.ev (y z) i))
    (fun _ => col d _ _) (d (DF.here _) (u.up.up.ev (DF.here _)) (v.up.up.ev (DF.here _)))

theorem combine_at (d : Equations.Ternary V α) (e : V.mem i I) (x y) :
    V.ev (combine V I α x y) i = α i (V.ev x i) (V.ev y i) :=
  valueAt (φ:=fun j => α j (V.ev x j) (V.ev y j)) (col d x y) e
end Records
end Interval
end IU1636.Relative
