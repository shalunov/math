import ProfilesCorrection1636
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

namespace Chosen
variable (u : Chosen t' d' δ) (C : Stitch.Power H (Grid V))

def Single (t : Cosets.Layer H) (d : Character t.K D') (δ : V.obj → V.obj → V.obj) (k : V.obj)
    (A : Point H → Point H) (y : Point D') :=
  A 1 = 1 ∧ ∀ x, δ k k = paint t d x x → d.val (A x) = y

def Coordinate (u : Chosen t' d' δ) (C : Stitch.Power H (Grid V))
    (k : V.obj) (A : Point H → Point H) (x : Point C.H) :=
  ∀ i j, V.mem i (Idx V) → V.mem j (Idx V) →
    C.get x (V.ordered i j) = A (u.factor k i j)

variable {u C} {A' : Point H → Point H} {z : Point C.H} {y : Point D'}

theorem diag_pay (a : V.mem k (Idx V)) (e : δ k k = paint t' d' a' a')
    (s : Single t' d' δ k A' y) (c : u.Coordinate C k A' z) (b : V.mem i (Idx V)) :
    pay C d' z i i = if k=i then y else 1 := by
  rw [pay,c _ _ b b]
  split
  · rename_i h
    subst i
    rw [u.atD]
    exact s.2 _ (u.diagonal a a' e)
  rename_i h
  rw [u.zero h h,s.1,Profiles.unit d' t'.central.sub]

theorem single_pay (a : V.mem k (Idx V)) (e : δ k k = paint t' d' a' a')
    (s : Single t' d' δ k A' y) (c : u.Coordinate C k A' z)
    (b : V.mem i (Idx V)) (f : V.mem j (Idx V)) (v : u.edge i j) :
    pay C d' z i j = pay C d' z i i * pay C d' z j j := by
  rw [diag_pay a e s c b,diag_pay a e s c f,pay,c _ _ b f]
  by_cases h : k=i
  · subst k
    rw [u.atL v,ite_eq_left rfl,ite_eq_right (u.ne v.1),mul_one]
    exact s.2 _ v.2.1
  by_cases h' : k=j
  · subst k
    rw [u.atR v,ite_eq_right h,ite_eq_left rfl,one_mul]
    exact s.2 _ v.2.2.1
  rw [u.zero h h',s.1,Profiles.unit d' t'.central.sub,ite_eq_right h,ite_eq_right h',one_mul]

theorem single_sum (a : V.mem k (Idx V)) (e : δ k k = paint t' d' a' a')
    (s : Single t' d' δ k A' y) (c : u.Coordinate C k A' z)
    (g : Abelian D') (op : Operator D' (Grid V)) :
    (u.character C g op).val z = y := by
  change op.apply (u.score C z) = y
  have f (p) (v : V.mem p (Grid V)) (n : p ≠ V.ordered k k) : u.score C z p = 1 := by
    obtain ⟨i,j,b,h,rfl⟩ := (cross_spec V _ _ _).mp v
    simp only [score,π₀_pair,π₁_pair,corrected,adjust]
    split
    · rename_i w
      subst j
      rw [diag_pay a e s c b,ite_eq_right (show k ≠ i from fun q => n (by rw [q]))]
    split
    · rename_i l
      rw [single_pay a e s c b h l,mul_inv_cancel]
    rfl
  rw [op.single (u.internal C z) (pair_mem a a) f]
  simp only [score,π₀_pair,π₁_pair,corrected,adjust,ite_true,diag_pay a e s c a]
end Chosen
end Profiles
end Interval
end IU1636.Relative
