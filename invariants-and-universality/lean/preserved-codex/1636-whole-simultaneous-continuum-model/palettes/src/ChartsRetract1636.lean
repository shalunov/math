import ChartsSignals1636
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
namespace Charts
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}

/-- Borel retract of a countable binary cube, with internal encoding and decoding. -/
structure Presentation (V : ZFCModel.{0}) (X : V.obj) where
  K : V.obj
  put : V.obj → V.obj
  read : V.obj → V.obj
  low : V.AtMost K V.omega
  encode : InternalFn V put
  decode : InternalFn V read
  codes : ∀ x, V.mem x X → V.mem (put x) (V.power K)
  typed : ∀ x, V.mem x (V.power K) → V.mem (read x) X
  left : ∀ x, V.mem x X → read (put x) = x
  norm : ∀ {Z A} {α : V.obj → V.obj}, Family V Z A → InternalFn V α →
    (∀ t, V.mem t Z → V.mem (α t) (V.power K)) → Signal V Z A K α →
    Signal V Z A K (fun t => put (read (α t)))

namespace Presentation
variable (P' : Presentation V X)

def Plot (Z A : V.obj) (f : V.obj → V.obj) :=
  InternalFn V f ∧ (∀ t, V.mem t Z → V.mem (f t) X) ∧
    Signal V Z A P'.K (fun t => P'.put (f t))

theorem injective (i : V.mem x X) (j : V.mem y X) (e : P'.put x = P'.put y) : x=y :=
  (P'.left _ i).symm.trans ((congrArg P'.read e).trans (P'.left _ j))

theorem decoded (a : Family V Z A) (d : InternalFn V α)
    (r : ∀ t, V.mem t Z → V.mem (α t) (V.power P'.K))
    (s : Signal V Z A P'.K α) : P'.Plot Z A (fun t => P'.read (α t)) :=
  ⟨fun t => P'.decode (d t),fun _ h => P'.typed _ (r _ h),P'.norm a d r s⟩

theorem const (a : Family V Z A) (i : V.mem x X) : P'.Plot Z A (fun _ => x) :=
  ⟨fun _ => DF.const _ _,fun _ _ => i,fun _ _ => constant a _⟩

theorem equal_plot (a : Family V Z A) (i : P'.Plot Z A α) (j : P'.Plot Z A β) :
    Event V Z A (fun t => α t = β t) := by
  have h := equal (α:=fun t => P'.put (α t)) (β:=fun t => P'.put (β t)) a P'.low
    (fun t => P'.encode (i.1 t)) (fun t => P'.encode (j.1 t)) i.2.2 j.2.2
    (fun _ u => P'.codes _ (i.2.1 _ u)) (fun _ u => P'.codes _ (j.2.1 _ u))
  exact h.congr fun _ u => ⟨P'.injective (i.2.1 _ u) (j.2.1 _ u),congrArg P'.put⟩

theorem range :
    ∃ R, Standard V.toSets R P'.K ∧ ∀ y, V.mem y R ↔ ∃ x, V.mem x X ∧ P'.put x = y := by
  obtain ⟨R,r,_⟩ := image_family (φ:=P'.put) P'.encode X
  have l : V.sub R (V.power P'.K) := by
    intro y b
    obtain ⟨x,g,rfl⟩ := (r y).mp b
    exact P'.codes x g
  refine ⟨R,⟨P'.low,l,?_⟩,r⟩
  intro A a b
  have c := Discrete.family a
  apply Discrete.by_bits l c
  have z : Signal V (V.power P'.K) A P'.K id := b
  apply (equal (α:=fun x => P'.put (P'.read x)) (β:=id) c P'.low
    (fun t => P'.encode (P'.decode t)) (fun t => t)
    (P'.norm (α:=id) c (fun t => t) (fun _ h => h) z) z
    (fun _ h => P'.codes _ (P'.typed _ h)) (fun _ h => h)).congr
  intro y h
  rw [r]
  refine ⟨fun e => ⟨_,P'.typed _ h,e⟩,?_⟩
  rintro ⟨x,i,rfl⟩
  exact congrArg P'.put (P'.left _ i)
end Presentation
end Charts
end Interval
end IU1636.Relative
