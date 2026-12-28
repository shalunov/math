import ProfilesGraph1636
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

theorem branchDG {p : 𝒳 → Prop} {a b : 𝒳 → Point G} [∀ z, Decidable (p z)]
    (d : DP (bindC 𝒞) (fun z => p z.1)) (u : DG 𝒞 a) (v : DG 𝒞 b) :
    DG 𝒞 (fun z => if p z then a z else b z) := by
  change DF 𝒞 (fun z => (if p z then a z else b z).v)
  simp only [apply_ite Point.v]
  exact branch d u.val v.val

namespace Chosen
variable (u : Chosen t' d' δ)

def factor (a i j : V.obj) :=
  if i=j then if a=i then u.left i i else 1
  else if u.edge i j then if a=i then u.left i j else if a=j then u.right i j else 1
  else 1

theorem df {l p q : 𝒳 → V.obj} (r : DF 𝒞 l) (a : DF 𝒞 p) (b : DF 𝒞 q) :
    DG 𝒞 (fun z => u.factor (l z) (p z) (q z)) := by
  unfold factor
  apply branchDG
  · exact DP.eq a.up b.up
  · apply branchDG
    · exact DP.eq r.up a.up
    · exact u.leftDF a a
    exact DG.const _ _
  apply branchDG
  · exact u.edgeDP a.up b.up
  · apply branchDG
    · exact DP.eq r.up a.up
    · exact u.leftDF a b
    apply branchDG
    · exact DP.eq r.up b.up
    · exact u.rightDF a b
    exact DG.const _ _
  exact DG.const _ _

theorem zero (a : k ≠ i) (b : k ≠ j) : u.factor k i j = 1 := by
  simp only [factor,ite_eq_right a,ite_eq_right b,ite_self]
theorem atD (i : V.obj) : u.factor i i i = u.left i i := by
  rw [factor,ite_eq_left rfl,ite_eq_left rfl]
theorem atL (h : u.edge i j) : u.factor i i j = u.left i j := by
  rw [factor,ite_eq_right (u.ne h.1),ite_eq_left h,ite_eq_left rfl]
theorem atR (h : u.edge i j) : u.factor j i j = u.right i j := by
  rw [factor,ite_eq_right (u.ne h.1),ite_eq_left h,ite_eq_right (u.ne h.1).symm,ite_eq_left rfl]

def along (k i) := (u.factor k (π₀ V i) (π₁ V i)).v
theorem alongDF (k) : InternalFn V (u.along k) :=
  fun a => (u.df (DF.const _ _) (fieldDF _ false a) (fieldDF _ true a)).val

variable (C : Stitch.Power H (Grid V))
def gen (k : V.obj) : Point C.H :=
  ⟨vec V (Grid V) (u.along k),(C.carrier _).mpr (vector (α:=u.along k) (u.alongDF k)
    (fun _ _ => Point.mem _))⟩

theorem genDF {l : 𝒳 → V.obj} (d : DF 𝒞 l) :
    DG 𝒞 (fun t => u.gen C (l t)) :=
  vectorsDF (φ:=fun z => u.along (l z)) (fun _ => u.alongDF _)
    (u.df d.up.up (fieldDF _ false (DF.here _)) (fieldDF _ true (DF.here _))).val

theorem eval (a : V.mem i (Idx V)) (b : V.mem j (Idx V)) (k) :
    C.get (u.gen C k) (V.ordered i j) = u.factor k i j := by
  apply Point.ext
  rw [Stitch.Power.get,point_v (C.map _) (pair_mem a b),ev_map (C.map _) (pair_mem a b)]
  have l := Interval.value (α:=u.along k) (u.alongDF k) (pair_mem a b)
  simp only [along,π₀_pair,π₁_pair] at l
  exact l
end Chosen
end Profiles
end Interval
end IU1636.Relative
