import ProfilesSingles1636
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
variable {u : Chosen t' d' δ} {C : Stitch.Power H (Grid V)} {A' : Point H → Point H → Point H}
    {z : Point C.H} {y : Point D'}

def Double (u : Chosen t' d' δ) (C : Stitch.Power H (Grid V))
    (i j : V.obj) (A : Point H → Point H → Point H) (x : Point C.H) :=
  (∀ a, A a 1 = 1) ∧ (∀ b, A 1 b = 1) ∧ ∀ p q, V.mem p (Idx V) → V.mem q (Idx V) →
    C.get x (V.ordered p q) = A (u.factor i p q) (u.factor j p q)

theorem Double.flip (d : u.Double C i j A' z) :
    u.Double C j i (fun a b => A' b a) z := ⟨d.2.1,d.1,d.2.2⟩

theorem inactive (d : u.Double C i j A' z) (a : V.mem i (Idx V)) (e : u.edge i j)
    (b : V.mem p (Idx V)) (c : V.mem q (Idx V)) (n : V.ordered p q ≠ V.ordered i j) :
    C.get z (V.ordered p q) = 1 := by
  rw [d.2.2 _ _ b c]
  by_cases v : i=p
  · subst p
    rw [u.zero (u.ne e.1).symm (show j ≠ q from fun t => n (by rw [t])),d.1]
  by_cases w : i=q
  · subst q
    by_cases h : j=p
    · subst p
      have l : ¬u.edge j i := fun r => u.asymm a e.1 r.1
      rw [factor,ite_eq_right (u.ne e.1).symm,ite_eq_right l,d.2.1]
    rw [u.zero h (u.ne e.1).symm,d.1]
  rw [u.zero v w,d.2.1]

theorem double_sum (d : u.Double C i j A' z) (a : V.mem i (Idx V))
    (b : V.mem j (Idx V)) (e : u.edge i j)
    (g : Abelian D') (op : Operator D' (Grid V)) :
    (u.character C g op).val z = d'.val (A' (u.left i j) (u.right i j)) := by
  have r (k) (h : V.mem k (Idx V)) : pay C d' z k k = 1 := by
    have v : V.ordered k k ≠ V.ordered i j := fun l =>
      u.ne e.1 ((ordered_inj (M:=V) l).1.symm.trans (ordered_inj (M:=V) l).2)
    rw [pay,inactive d a e h h v,Profiles.unit d' t'.central.sub]
  change op.apply (u.score C z) = _
  have f (k) (h : V.mem k (Grid V)) (n : k ≠ V.ordered i j) : u.score C z k = 1 := by
    obtain ⟨p,q,l,m,rfl⟩ := (cross_spec V _ _ _).mp h
    have w : pay C d' z p q = 1 := by
      rw [pay,inactive d a e l m n,Profiles.unit d' t'.central.sub]
    simp only [score,π₀_pair,π₁_pair,corrected,adjust,w,r p l,r q m,one_mul,inv_one,ite_self]
  rw [op.single (u.internal C z) (pair_mem a b) f]
  simp only [score,π₀_pair,π₁_pair,corrected,adjust,ite_eq_right (u.ne e.1),ite_eq_left e,
    r i a,r j b,inv_one,mul_one]
  rw [pay,d.2.2 _ _ a b,u.atL e,u.atR e]
end Chosen
end Profiles
end Interval
end IU1636.Relative
