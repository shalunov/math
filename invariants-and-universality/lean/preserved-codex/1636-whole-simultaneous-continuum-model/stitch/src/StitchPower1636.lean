import StitchSelect1636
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

open Multiplication Language
structure Power (G : GroupCode V) (I : V.obj) where
  H : GroupCode V
  carrier : ∀ x, V.mem x H.carrier ↔ V.Map x I G.carrier
  law : ∀ x y : Point H, (x*y).v = op (I:=I) G x.v y.v

def minus (G : GroupCode V) (I x : V.obj) := vec V I (fun i => ((point G x i)⁻¹).v)

theorem minusDF (G : GroupCode V) (I : V.obj) : InternalFn V (minus G I) := by
  intro _ _ x d
  apply vectorsDF (φ:=fun z i => ((point G (x z) i)⁻¹).v)
  · intro _ _ _ _ a
    exact (DG.read ((DF.const _ _).ev a)).inv.val
  exact (DG.read (d.up.up.ev (DF.here _))).inv.val

theorem make_power (G : GroupCode V) (I : V.obj) : Nonempty (Power G I) := by
  obtain ⟨X,m⟩ := V.map_space I G.carrier
  have b : Binary V (Conjugation.operation G V.empty) := Expansion.binary (Conjugation.ternary G) V.empty
  have c : OnSet V X (op (I:=I) G) :=
    powerClosed b (Conjugation.closed G _ (two_tags V).1) m
  have p (x) : V.Map (minus G I x) I G.carrier :=
    vector (by unfold InternalFn point;intro _ _ _ a;expo1636) (fun _ _ => Point.mem _)
  have v (x i) (e : V.mem i I) : point G (minus G I x) i = (point G x i)⁻¹ := by
    apply Point.ext
    rw [point_v (p _) e,ev_map (p _) e]
    exact value (by unfold InternalFn point;intro _ _ _ a;expo1636) e
  have z : V.Map (silent V I G.id) I G.carrier :=
    vector (constDF V G.id) (fun _ _ => G.unit_mem)
  have l (i) (e : V.mem i I) : point G (silent V I G.id) i = 1 :=
    Point.ext ((point_v z e).trans (silent_at G.unit_mem e))
  have g : Data V X (silent V I G.id) (op (I:=I) G) (minus G I) := by
    refine ⟨powerBin b _,minusDF _ _,c,fun _ _ => (m _).mpr (p _),(m _).mpr z,?_,?_,?_⟩
    · intro x y w a s t
      apply point_ext ((m _).mp (c (c a s) t)) ((m _).mp (c a (c s t)))
      intro i e
      rw [coord ((m _).mp (c a s)) ((m _).mp t) e,
        coord ((m _).mp a) ((m _).mp (c s t)) e,
        coord ((m _).mp a) ((m _).mp s) e,coord ((m _).mp s) ((m _).mp t) e,mul_assoc]
    · intro x a
      apply point_ext ((m _).mp (c ((m _).mpr z) a)) ((m _).mp a)
      intro i e
      rw [coord z ((m _).mp a) e,l _ e,one_mul]
    intro x a
    apply point_ext ((m _).mp (c ((m _).mpr (p x)) a)) z
    intro i e
    rw [coord (p x) ((m _).mp a) e,v _ _ e,l _ e,inv_mul_cancel]
  obtain ⟨H,rfl,_,u,_⟩ := g.group
  exact ⟨H,m,fun x y => u _ _ x.mem y.mem⟩
end Stitch
end Interval
end IU1636.Relative
