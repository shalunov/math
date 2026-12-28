import FoldOperator1636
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
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}
variable {R' : Presentation V B'.H.carrier} {u : V.obj → Point B'.H}
variable {c' : Cover Q' Z A} {op' : Operator B'}

variable (c' : Cover Q' Z A) (B' : Sparse.Sum G I)

def listed (E t i : V.obj) := ∃ j, V.mem j E ∧ c'.val j t = i

theorem listedD {a b c : 𝒳 → V.obj} (k : DF 𝒞 a) (l : DF 𝒞 b) (m : DF 𝒞 c) :
    DP 𝒞 (fun z => listed c' (a z) (b z) (c z)) :=
  DP.some ((DP.mem (DF.here _) k.up).both (DP.eq (c'.df (DF.here _) l.up) m.up))

theorem listed_event (a : Family V Z A) (f : FiniteSet V E) (p : Q'.Plot Z A α) :
    Event V Z A (fun t => listed c' E t (α t)) :=
  a.some (L₀:=fun j t => c'.val j t = α t) (finite_low f (omegaInf V))
    (fun j t => DP.eq (c'.df j t) (p.1 t)) (fun _ _ => Q'.equal_plot a (c'.plot _) p)

def partEntry (E t : V.obj) (x : Point B'.H) (i : V.obj) :=
  if listed c' E t i then V.ev x.v i else G.id

def partialSum (E t : V.obj) (x : Point B'.H) : Point B'.H :=
  Point.read B'.H (vec V I (partEntry c' B' E t x))

theorem partD' (E t : V.obj) (x : Point B'.H) : InternalFn V (partEntry c' B' E t x) :=
  fun k => branch (listedD _ (DF.const _ E) (DF.const _ t) k.up)
    ((DF.const _ x.v).ev k) (DF.const _ _)

theorem partialD {a b : 𝒳 → V.obj} {v : 𝒳 → Point B'.H}
    (k : DF 𝒞 a) (l : DF 𝒞 b) (m : DG 𝒞 v) :
    DG 𝒞 (fun z => partialSum c' B' (a z) (b z) (v z)) :=
  DG.read (vectorsDF (φ:=fun z => partEntry c' B' (a z) (b z) (v z)) (fun _ => partD' _ _ _ _ _)
    (branch (listedD c' k.up.up.up l.up.up.up (DF.here _).up)
      (m.val.up.up.ev (DF.here _)) (DF.const _ _)))

theorem partial_get (x : Point B'.H) (E t) (a : V.mem i I) :
    B'.get (partialSum c' B' E t x) i = if listed c' E t i then B'.get x i else 1 := by
  let φ := partEntry c' B' E t x
  have m : V.Map (vec V I φ) I G.carrier := by
    apply vector (partD' _ _ _ _ _)
    intro k b
    unfold partEntry
    split
    · exact ev_mem (B'.map x) b
    exact G.unit_mem
  have e (k) (b : V.mem k I) : V.ev (vec V I φ) k = φ k :=
    (ev_map m b).trans (value (partD' _ _ _ _ _) b)
  have h : V.mem (vec V I φ) B'.H.carrier := by
    apply (B'.carrier _).mpr
    refine ⟨m,finite_sub ?_ (B'.bound x)⟩
    intro k p
    obtain ⟨b,n⟩ := support_iff.mp p
    rw [e _ b] at n
    unfold φ partEntry at n
    split at n
    · exact support_iff.mpr ⟨b,n⟩
    exact (n rfl).elim
  let y : Point B'.H := ⟨_,h⟩
  have z : partialSum c' B' E t x = y := Point.read_v y
  apply Point.ext
  rw [z,B'.at_val a,e _ a]
  unfold φ partEntry
  split
  · exact (B'.at_val a x).symm
  rfl
end Fold
end Interval
end IU1636.Relative
