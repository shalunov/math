import CosetsIntegral1636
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
namespace Cosets
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic

def Span (K B : Point G → Prop) := Hull (fun x => K x ∨ B x)
def Free (K B : Point G → Prop) :=
  ∀ x, B x → ∀ n, Span K (Without B x) (power x n) → K (power x n)

structure Stage (K P B : Point G → Prop) : Prop where
  group : Cyclic.Group P
  defined : Definable B
  center : Included K P
  generators : Included B P
  independent : Free K B
  whole : Included P (Span K B)

theorem span_group (k : Definable K') (b : Definable B') :
    Cyclic.Group (Span K' B') :=
  hull_group (fun a => (k a).either (b a))

theorem Arrow.pull (u : Arrow G H) {P : Point H → Prop} (p : Cyclic.Group P) :
    Cyclic.Group (fun x => P (u.val x)) := by
  refine ⟨fun x => p.1 (u.df x),by change P (u.val 1);rw [u.one];exact p.one,?_,?_⟩
  · intro x y a b
    rw [u.times]
    exact p.times a b
  intro x a
  rw [u.inverse]
  exact p.inv a

namespace Quot
variable (u' : Quot K' H)

def lift (I : V.obj) (x : Point G) :=
  part H I (u'.val x) ∧ u'.sectionAt (u'.val x) = x

theorem liftD (I : V.obj) : Definable (u'.lift I) :=
  fun a => (partD H I (u'.df a)).both (IU16410.DP.eqG (u'.lift_df (u'.df a)) a)

theorem independent (a : Independent (part H I)) : Free K' (u'.lift I) := by
  intro x b n h
  let C := Without (part H I) (u'.val x)
  have g := hull_group (withoutD (partD H I) (u'.val x))
  have t : Included (fun z => K' z ∨ Without (u'.lift I) x z)
      (fun z => Hull C (u'.val z)) := by
    intro z l
    rcases l with k|⟨j,e⟩
    · rw [(u'.kernel _).mpr k]
      exact g.one
    exact seed (K':=C) ⟨j.1,fun f => e (j.2.symm.trans ((congrArg u'.sectionAt f).trans b.2))⟩
  have v : Hull C (u'.val (power x n)) := hull_le (Arrow.pull u'.toArrow g) t _ h
  rw [u'.toArrow.pow] at v
  rw [←u'.kernel,u'.toArrow.pow]
  exact a _ b.1 _ v

theorem all (k : Cyclic.Group K') (a : Included (part H X) (Hull (part H I))) :
    Included (fun x => part H X (u'.val x)) (Span K' (u'.lift I)) := by
  have g := span_group k.1 (u'.liftD I)
  have t : Included (part H I) (u'.toArrow.image (Span K' (u'.lift I))) := by
    intro y b
    refine ⟨u'.sectionAt y,seed (.inr ?_),u'.back y⟩
    unfold lift
    rw [u'.back]
    exact ⟨b,rfl⟩
  intro x b
  obtain ⟨z,f,e⟩ := hull_le (u'.toArrow.subgroup g) t _ (a _ b)
  have j : Span K' (u'.lift I) (x*z⁻¹) := seed (.inl ((u'.eq_iff _ _).mp e.symm))
  rw [←inv_mul_cancel_right x z]
  exact g.times j f

theorem stage (k : Cyclic.Group K') (p : Cyclic.Group (part H X))
    (a : Basis (part H X) I) : Stage K' (fun x => part H X (u'.val x)) (u'.lift I) :=
  ⟨Arrow.pull u'.toArrow p,u'.liftD I,
    fun x b => by rw [(u'.kernel _).mpr b];exact p.one,
    fun _ b => a.2.1 _ b.1,u'.independent a.2.2.1,u'.all k a.2.2.2⟩
end Quot
end Cosets
end Interval
end IU1636.Relative
