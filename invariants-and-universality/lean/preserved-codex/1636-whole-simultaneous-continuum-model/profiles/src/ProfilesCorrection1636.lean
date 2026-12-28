import ProfilesGenerators1636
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

variable {N : GroupCode V} {P' : Point G → Prop}
theorem unit (c : Character P' D') (g : Cyclic.Group P') : c.val 1 = 1 := by
  have e := c.times 1 1 g.one g.one
  rw [mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

namespace Chosen
variable (u : Chosen t' d' δ)
def adjust (i j : V.obj) (x y z : Point D') :=
  if i=j then x else if u.edge i j then x * (y*z)⁻¹ else 1

theorem adjustD {i j : 𝒳 → V.obj} {x y z : 𝒳 → Point D'}
    (a : DF 𝒞 i) (b : DF 𝒞 j) (p : DG 𝒞 x) (q : DG 𝒞 y) (r : DG 𝒞 z) :
    DG 𝒞 (fun t => u.adjust (i t) (j t) (x t) (y t) (z t)) := by
  unfold adjust
  apply branchDG
  · exact DP.eq a.up b.up
  · exact p
  apply branchDG
  · exact u.edgeDP a.up b.up
  · exact p.mul (q.mul r).inv
  exact DG.const _ _

theorem adjust_mul (d : Abelian D') (i j : V.obj) (x y z a b c : Point D') :
    u.adjust i j (x*a) (y*b) (z*c) = u.adjust i j x y z * u.adjust i j a b c := by
  unfold adjust
  split
  · rfl
  split
  · let _ : CommGroup (Point D') :=
      { (inferInstance : _root_.Group (Point D')) with mul_comm := d }
    simp only [mul_inv_rev]
    ac_rfl
  exact (one_mul _).symm

variable (C : Stitch.Power H (Grid V))

def pay (d : Character t'.K D') (x : Point C.H) (i j : V.obj) :=
  d.val (C.get x (V.ordered i j))

def corrected (x : Point C.H) (i j : V.obj) :=
  u.adjust i j (pay C d' x i j) (pay C d' x i i) (pay C d' x j j)
def score (x : Point C.H) (k : V.obj) := u.corrected C x (π₀ V k) (π₁ V k)

theorem scoreD {x : 𝒳 → Point C.H} {k : 𝒳 → V.obj}
    (a : DG 𝒞 x) (e : DF 𝒞 k) : DG 𝒞 (fun t => u.score C (x t) (k t)) := by
  have i := fieldDF _ false e
  have j := fieldDF _ true e
  exact u.adjustD i j (d'.df (C.df a (i.ordered j))) (d'.df (C.df a (i.ordered i)))
    (d'.df (C.df a (j.ordered j)))
theorem internal (x : Point C.H) : Internal (u.score C x) :=
  fun a => (u.scoreD C (DG.const _ _) a).val

theorem pay_mul (d : Character t'.K D') (x y : Point C.H)
    (a : C.all t' x) (b : C.all t' y) (h : V.mem i (Idx V)) (l : V.mem j (Idx V)) :
    pay C d (x*y) i j = pay C d x i j * pay C d y i j := by
  have m := pair_mem h l
  unfold pay
  rw [C.times m,d.times _ _ (a _ m) (b _ m)]

def character (g : Abelian D') (op : Operator D' (Grid V)) : Character (C.layer t').K D' where
  val x := op.apply (u.score C x)
  df := by
    intro _ _ a b
    exact op.df (Φ:=fun i => u.score C (a i)) (fun _ => u.internal C _)
      (u.scoreD C b.up.up (DF.here _))
  times := by
    intro x y a b
    apply op.times (u.internal C x) (u.internal C y) (u.internal C (x*y))
    intro i e
    obtain ⟨i,j,h,l,rfl⟩ := (cross_spec V _ _ _).mp e
    simp only [score,π₀_pair,π₁_pair,corrected,pay_mul C d' x y a b h l,
      pay_mul C d' x y a b h h,pay_mul C d' x y a b l l,u.adjust_mul g]
end Chosen
end Profiles
end Interval
end IU1636.Relative
