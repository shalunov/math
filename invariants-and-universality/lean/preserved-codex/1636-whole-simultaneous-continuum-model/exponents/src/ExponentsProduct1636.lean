import ExponentsRoots1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}

def point (G : GroupCode V) (x t : V.obj) : Point G := Point.read G (V.ev x t)

theorem point_v (h : V.Map x I G.carrier) (e : V.mem t I) :
    (point G x t).v = V.ev x t :=
  congrArg Point.v (Point.read_v ⟨_,ev_mem h e⟩)

theorem point_ext (a : V.Map x I G.carrier) (b : V.Map y I G.carrier)
    (h : ∀ t, V.mem t I → point G x t = point G y t) : x = y := by
  apply ev_ext a b
  intro t e
  rw [←point_v a e,←point_v b e,h _ e]

def op {I : V.obj} (G : GroupCode V) := powerOp V I (Conjugation.operation G V.empty)

theorem coord (a : V.Map x I G.carrier) (b : V.Map y I G.carrier) (e : V.mem t I) :
    point G (op (I:=I) G x y) t = point G x t * point G y t := by
  have h := (powerVal (Expansion.binary (Conjugation.ternary G) _)
    (Conjugation.closed G _ (two_tags V).1) a b e).trans
    (Conjugation.productAt G (ev_mem a e) (ev_mem b e))
  have s : V.ev (op (I:=I) G x y) t = (point G x t * point G y t).v := by
    change _ = G.prod (point G x t).v (point G y t).v
    rw [point_v a e,point_v b e]
    exact h
  unfold point at *
  rw [s,Point.read_v]

theorem addition (g : Abelian G) (s : ∀ x, V.mem x S ↔ V.Map x I G.carrier) :
    Addition V S (silent V I G.id) (op (I:=I) G) := by
  have h : OnSet V S (op (I:=I) G) := powerClosed (Expansion.binary (Conjugation.ternary G) V.empty)
    (Conjugation.closed G _ (two_tags V).1) s
  have z : V.Map (silent V I G.id) I G.carrier :=
    vector (constDF V G.id) (fun _ _ => G.unit_mem)
  have v (t) (e : V.mem t I) : point G (silent V I G.id) t = 1 :=
    Point.ext ((point_v z e).trans (silent_at G.unit_mem e))
  refine ⟨powerBin (Expansion.binary (Conjugation.ternary G) _) _,h,?_,?_,(s _).mpr z,?_,?_⟩
  · intro x y w a b c
    apply point_ext ((s _).mp (h (h a b) c)) ((s _).mp (h a (h b c)))
    intro t e
    rw [coord ((s _).mp (h a b)) ((s _).mp c) e,
      coord ((s _).mp a) ((s _).mp (h b c)) e,
      coord ((s _).mp a) ((s _).mp b) e,coord ((s _).mp b) ((s _).mp c) e,mul_assoc]
  · intro x y a b
    apply point_ext ((s _).mp (h a b)) ((s _).mp (h b a))
    intro t e
    rw [coord ((s _).mp a) ((s _).mp b) e,coord ((s _).mp b) ((s _).mp a) e,g _ _]
  · intro x a
    apply point_ext ((s _).mp (h a ((s _).mpr z))) ((s _).mp a)
    intro t e
    rw [coord ((s _).mp a) z e,v _ e,mul_one]
  intro x a
  obtain ⟨y,b,u⟩ := V.func I G.carrier (fun t => ((point G x t)⁻¹).v)
    (by unfold point;expo1636) (fun _ _ => Point.mem _)
  refine ⟨y,(s _).mpr b,point_ext ((s _).mp (h a ((s _).mpr b))) z ?_⟩
  intro t e
  have l : point G y t = (point G x t)⁻¹ := Point.ext ((point_v b e).trans (u _ e))
  rw [coord ((s _).mp a) b e,v _ e,l,mul_inv_cancel]

end Exponents
end Interval
end IU1636.Relative
