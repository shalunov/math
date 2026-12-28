import StitchEmbedding1636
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
namespace Stitch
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

variable {s : Cosets.Layer G} {t : Cosets.Layer H}

inductive SortKind
| group
| ring

namespace SortKind

def term (m : SortKind) (s : Cosets.Layer G) (l : V.obj) (x y : Point G) : Point G :=
  match m with
  | group => if l = V.empty then x*y else x⁻¹
  | ring => if l = V.empty then s.br x y else if l = V.one then x*y else x⁻¹

def op (m : SortKind) (s : Cosets.Layer G) (l x y : V.obj) :=
  (m.term s l (Point.read G x) (Point.read G y)).v

def Models (m : SortKind) (s : Cosets.Layer G) (L E : V.obj) :=
  Equations.Satisfies V L E G.carrier G.id (m.op s)

variable (m : SortKind) (s : Cosets.Layer G)

theorem at_point (l : V.obj) (x y : Point G) : m.op s l x.v y.v = (m.term s l x y).v := by
  rw [op,Point.read_v,Point.read_v]

theorem ternary : Equations.Ternary V (m.op s) := by
  intro _ _ l x y d a b
  cases m
  · simp only [op,term,apply_ite Point.v]
    exact branch (DP.eq d.up (DF.const _ _)) ((DG.read a).mul (DG.read b)).val (DG.read a).inv.val
  simp only [op,term,apply_ite Point.v]
  exact branch (DP.eq d.up (DF.const _ _)) (s.df (DG.read a) (DG.read b)).val
    (branch (DP.eq d.up (DF.const _ _)) ((DG.read a).mul (DG.read b)).val (DG.read a).inv.val)

theorem closed (L : V.obj) : Equations.Closed V L G.carrier (m.op s) :=
  fun _ _ _ _ _ _ => Point.mem _

theorem natural (t : Cosets.Layer H) (q : Arrow G H)
    (b : ∀ x y, q.val (s.br x y) = t.br (q.val x) (q.val y)) (l) (x y : Point G) :
    q.val (m.term s l x y) = m.term t l (q.val x) (q.val y) := by
  cases m <;> simp only [term,apply_ite q.val,q.times,q.inverse,b]

theorem power_models (C : Power G I) (h : m.Models s L E) : m.Models (C.layer s) L E := by
  apply Equations.subpower (fun _ a => (C.carrier _).mp a) _ _ h
  · intro i a
    exact (point_v (C.map 1) a).symm.trans (congrArg Point.v (C.one a))
  intro l _ x y u v i a
  let r : Point C.H := ⟨x,u⟩
  let w : Point C.H := ⟨y,v⟩
  change V.ev (m.op (C.layer s) l r.v w.v) i = m.op s l (V.ev r.v i) (V.ev w.v i)
  rw [m.at_point,←point_v (C.map _) a,←point_v (C.map r) a,←point_v (C.map w) a,m.at_point]
  exact congrArg Point.v (m.natural (C.layer s) s (C.eval a) (C.br_at s a) l r w)

theorem group_models : group.Models s V.two E ↔ Conjugation.Models G E := by
  refine (Language.equations (μ:=group.op s) (fun _ _ _ _ _ _ => rfl)).symm.trans (Language.equations ?_)
  intro l a x y b c
  rw [op,show Point.read G x = ⟨x,b⟩ from Point.read_v (G:=G) ⟨_,b⟩,
     show Point.read G y = ⟨y,c⟩ from Point.read_v (G:=G) ⟨_,c⟩]
  rcases Conjugation.split_tag a with rfl|rfl
  · rw [term,ite_eq_left rfl,Conjugation.productAt G b c]
    rfl
  rw [term,ite_eq_right (two_tags V).2.2.symm,Conjugation.inverseAt G b]
  rfl
end SortKind
end Stitch
end Interval
end IU1636.Relative
