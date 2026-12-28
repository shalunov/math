import ProfilesBilinear1636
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

theorem power_at (k) (n : V.N) : u.Coordinate C k (fun z => power z n) (power (u.gen C k) n) := by
  intro i j a b
  exact ((C.eval (pair_mem a b)).pow _ _).trans (congrArg (fun z => power z n) (u.eval C a b k))

theorem test_power (a : V.mem k (Idx V)) (e : δ k k = paint t' d' a' a') (n : V.N) :
    (C.layer t').K (power (u.gen C k) n) ↔ t'.K (power a' n) := by
  have t (x) (h : δ k k = paint t' d' x x) : t'.K (power x n) ↔ t'.K (power a' n) :=
    (power_eq (read_color (h.symm.trans e)).1 n).1
  constructor
  · intro l
    have g := l _ (pair_mem a a)
    rw [u.power_at C k n _ _ a a,u.atD] at g
    exact (t _ (u.diagonal a a' e)).mp g
  intro b i h
  obtain ⟨i,j,p,q,rfl⟩ := (cross_spec V _ _ _).mp h
  rw [u.power_at C k n _ _ p q]
  have one : t'.K (power 1 n) := by rw [Exponents.unit];exact t'.central.sub.one
  by_cases r : k=i
  · subst i
    by_cases z : k=j
    · subst j
      rw [u.atD]
      exact (t _ (u.diagonal a a' e)).mpr b
    by_cases m : u.edge k j
    · rw [u.atL m]
      exact (t _ m.2.1).mpr b
    rw [factor,ite_eq_right z,ite_eq_right m]
    exact one
  by_cases w : k=j
  · subst j
    by_cases m : u.edge i k
    · rw [u.atR m]
      exact (t _ m.2.2.1).mpr b
    rw [factor,ite_eq_right (Ne.symm r),ite_eq_right m]
    exact one
  rw [u.zero r w]
  exact one

theorem pay_power (a : V.mem k (Idx V)) (e : δ k k = paint t' d' a' a') (n : V.N)
    (g : Abelian D') (op : Operator D' (Grid V)) :
    (u.character C g op).val (power (u.gen C k) n) = d'.val (power a' n) :=
  single_sum a e ⟨Exponents.unit n,fun _ h => (power_eq (read_color (h.symm.trans e)).1 n).2⟩
    (u.power_at C k n) g op
end Chosen
end Profiles
end Interval
end IU1636.Relative
