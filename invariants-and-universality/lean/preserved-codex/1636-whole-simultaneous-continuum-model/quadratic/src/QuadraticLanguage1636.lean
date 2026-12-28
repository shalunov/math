import QuadraticFree1636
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
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}

def minus (s : Scalars V) := (s.neg s.one).choose
theorem minus_mem (s : Scalars V) : V.mem (minus s) s.base := (s.neg s.one).choose_spec.1
theorem minus_eq (P : Space s) (a : V.mem x P.X) :
    P.plus x (P.scale (minus s) x) = P.O := by
  have e := P.sum s.one (minus_mem s) a
  rw [show s.add s.e (minus s) = s.z from (s.neg s.one).choose_spec.2,P.zs a,P.unit a] at e
  exact e.symm
def diff (P : Space s) (x y : V.obj) := P.plus x (P.scale (minus s) y)
theorem diffDF (P : Space s) : Binary V (diff P) := fun x y =>
  P.dp x (P.ds (DF.const _ _) y)
theorem diff_mem (P : Space s) (a : V.mem x P.X) (b : V.mem y P.X) : V.mem (diff P x y) P.X :=
  P.add a (P.smul (minus_mem s) b)
theorem diff_zero (P : Space s) (a : V.mem x P.X) (b : V.mem y P.X) :
    diff P x y = P.O ↔ x = y := by
  constructor
  · intro h
    apply P.cancel (P.smul (minus_mem s) b) a b
    rw [P.comm (P.smul (minus_mem s) b) a,P.comm (P.smul (minus_mem s) b) b,
      minus_eq P b]
    exact h
  rintro rfl
  exact minus_eq P a

def command (P : Space s) (γ : V.obj → V.obj → V.obj) (l x y : V.obj) :=
  if l = V.empty then γ x y else if l = V.one then P.plus x y else
  if l = V.two then P.scale (minus s) x else P.scale (π₁ V l) x

theorem cmdDF (d : Binary V γ) (P : Space s) : Equations.Ternary V (command P γ) := by
  intro _ _ _ _ _ m a b
  exact branch (DP.eq m.up (DF.const _ _)) (d a b)
    (branch (DP.eq m.up (DF.const _ _)) (P.dp a b)
    (branch (DP.eq m.up (DF.const _ _)) (P.ds (DF.const _ _) a) (P.ds (fieldDF _ true m) a)))

theorem cmd0 (P : Space s) (γ : V.obj → V.obj → V.obj) (x y : V.obj) :
    command P γ V.empty x y = γ x y := by rw [command,ite_eq_left rfl]
theorem cmd1 (P : Space s) (γ : V.obj → V.obj → V.obj) (x y : V.obj) :
    command P γ V.one x y = P.plus x y := by
  rw [command,ite_eq_right (Equations.tags_ne V).symm,ite_eq_left rfl]
theorem cmd2 (P : Space s) (γ : V.obj → V.obj → V.obj) (x y : V.obj) :
    command P γ V.two x y = P.scale (minus s) x := by
  have e : V.two ≠ V.one := by
    intro h
    exact IU16410.not_self V V.one (h ▸ (two_tags V).2.1)
  rw [command,ite_eq_right (nonempty_set (two_tags V).1),ite_eq_right e,ite_eq_left rfl]

theorem cmd_s (P : Space s) (γ : V.obj → V.obj → V.obj) (a x y : V.obj) :
    command P γ (V.ordered V.empty a) x y = P.scale a x := by
  have h : ¬ V.mem V.empty (V.ordered V.empty a) := by
    intro z
    rcases (V.laws.pair_spec (V.singleton V.empty) (V.pair V.empty a) _).mp z with e|e
    · exact nonempty_set ((V.singleton_iff_mem V.empty V.empty).mpr rfl) e.symm
    exact nonempty_set ((V.laws.pair_spec V.empty a V.empty).mpr (.inl rfl)) e.symm
  have n : V.ordered V.empty a ≠ V.one := fun e => h (e.symm ▸
    ((V.mem_succ V.empty V.empty).mpr (.inr rfl)))
  have m : V.ordered V.empty a ≠ V.two := fun e => h (e.symm ▸ (two_tags V).1)
  rw [command,ite_eq_right (Equations.pair_ne V _ _),ite_eq_right n,ite_eq_right m,π₁_pair]

theorem cmd_closed (d : Bilinear P P P γ) (a : Alphabet V.toSets s.base L) :
    Equations.Closed V L P.X (command P γ) := by
  intro l m x y h k
  rcases (a l).mp m with rfl|rfl|rfl|⟨u,t,rfl⟩
  · rw [cmd0]; exact (d.right h).into k
  · rw [cmd1]; exact P.add h k
  · rw [cmd2]; exact P.smul (minus_mem s) h
  rw [cmd_s]; exact P.smul t h

end Quadratic
end Interval
end IU1636.Relative
