import NativeClosure1634

/-! The same fusion argument applies to either order of the product,
and to the closed factor alone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

variable {V : ZFCModel.{0}} {P Q R : Poset V} {p q r s : V.obj}

structure Boxed (P Q R : Poset V) where
  pack : V.obj → V.obj → V.obj
  internal : ∀ {X : Type} {C : V.Ctx X} {a b : X → V.obj}, DF C a → DF C b →
    DF C (fun x => pack (a x) (b x))
  decompose : ∀ t, R.valid t → ∃ p q, P.valid p ∧ Q.valid q ∧ t = pack p q
  valid : ∀ {p q}, P.valid p → Q.valid q → R.valid (pack p q)
  refine : ∀ {p q r s}, P.valid p → Q.valid q → P.valid r → Q.valid s →
    (Refines R (pack p q) (pack r s) ↔ Refines P p r ∧ Refines Q q s)

def directBox (P Q : Poset V) : Boxed P Q (pairOrder V P Q) :=
  ⟨V.ordered,fun i j => i.ordered j,fun _ h => h,fun i j => pair_valid.mpr ⟨i,j⟩,
    fun _ _ _ _ => pair_refines⟩
def reverseBox (P Q : Poset V) : Boxed P Q (pairOrder V Q P) :=
  ⟨fun p q => V.ordered q p,fun i j => j.ordered i,by
    rintro _ ⟨q,p,j,i,e⟩
    exact ⟨p,q,i,j,e⟩,fun i j => pair_valid.mpr ⟨j,i⟩,
    fun _ _ _ _ => pair_refines.trans and_comm⟩

def unitOrder (V : ZFCModel.{0}) : Poset V where
  valid t := V.mem t (V.singleton V.empty)
  below _ _ := True
  refl := fun _ _ => trivial
  trans := fun _ _ _ _ _ => trivial

theorem unit_eq (u : (unitOrder V).valid p) : p = V.empty :=
  ((V.laws.pair_spec _ _ _).mp u).elim id id

theorem unit_code (V : ZFCModel.{0}) : Coded V (unitOrder V) := by
  obtain ⟨L,e⟩ := V.defineRel (V.singleton V.empty) (V.singleton V.empty) (fun p _ => p = p)
    (by slots1634)
  exact ⟨_,L,fun _ => Iff.rfl,e.1,fun _ _ h j => ⟨fun _ => trivial,fun _ => (e.2 _ _ h j).mpr rfl⟩⟩

theorem unit_ccc (V : ZFCModel.{0}) : Chain (unitOrder V) V.omega := by
  intro A k
  exact sub_bound fun _ h => (unit_eq (k.1 _ h)).symm ▸ V.laws.infinity.1.1

def singleBox (P : Poset V) : Boxed P (unitOrder V) P :=
  ⟨fun p _ => p,fun i _ => i,fun t h => ⟨t,V.empty,h,
    (V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩,fun i _ => i,
    fun _ j _ k => ⟨fun m => ⟨m,j,k,trivial⟩,And.left⟩⟩

def Compatible (P : Poset V) (p q : V.obj) := ∃ r, Refines P r p ∧ Refines P r q

theorem Compatible.symm (x : Compatible P p q) : Compatible P q p := by
  obtain ⟨_,i,j⟩ := x
  exact ⟨_,j,i⟩

def Comparable (P : Poset V) (p q : V.obj) := Refines P p q ∨ Refines P q p

theorem Comparable.symm (x : Comparable P p q) : Comparable P q p := Or.symm x

noncomputable section
abbrev hard (V : ZFCModel.{0}) (t : V.obj) := π₀ V (π₀ V t)
abbrev soft (V : ZFCModel.{0}) (t : V.obj) := π₁ V (π₀ V t)
abbrev arg (V : ZFCModel.{0}) (t : V.obj) := π₀ V (π₁ V t)
abbrev res (V : ZFCModel.{0}) (t : V.obj) := π₁ V (π₁ V t)
abbrev datum (V : ZFCModel.{0}) (p q x y : V.obj) :=
  V.ordered (V.ordered p q) (V.ordered x y)

theorem hardDF (V : ZFCModel.{0}) : InternalFn V (hard V) :=
  fun d => fieldDF V false (fieldDF V false d)
theorem softDF (V : ZFCModel.{0}) : InternalFn V (soft V) :=
  fun d => fieldDF V true (fieldDF V false d)
theorem argDF (V : ZFCModel.{0}) : InternalFn V (arg V) :=
  fun d => fieldDF V false (fieldDF V true d)
theorem resDF (V : ZFCModel.{0}) : InternalFn V (res V) :=
  fun d => fieldDF V true (fieldDF V true d)

def apart (P Q : Poset V) (t u : V.obj) :=
  Comparable P (hard V t) (hard V u) ∧
    (arg V t = arg V u → ¬ Compatible Q (soft V t) (soft V u))

theorem apartDP (a : Coded V P) (b : Coded V Q) : Bin V (apart P Q) := by
  unfold apart Comparable Compatible
  apply DP.both
  · apply DP.either
    · exact refinesDP a (hardDF V (DF.here _).up) (hardDF V (DF.here _))
    exact refinesDP a (hardDF V (DF.here _)) (hardDF V (DF.here _).up)
  apply DP.imp (DP.eq (argDF V (DF.here _).up) (argDF V (DF.here _)))
  apply DP.neg
  apply DP.some
  exact (refinesDP b (DF.here _) (softDF V (DF.here _).up.up)).both
    (refinesDP b (DF.here _) (softDF V (DF.here _).up))

end
end IU1634.Native
