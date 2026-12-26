import IU1635Density
/-! §16.3.5, final reduction to just the clean-pair step of 1.16.
The named comparison conclusion is proved from the local step, with
no extra D² assumption and no chain-condition hypothesis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

open Gates MixedSupport.Gate

structure Original (θ ν : Cardinal.{u}) where
  f : Stage θ → Bank θ ν
  m : Stations θ ν
  lists : Lists f
  capture : Captures (m.script f).real

def original (h : Hyp (succ ν) θ ν) : Original θ ν :=
  let f := (book h).choose
  let hm := Script.captured h f
  ⟨f,hm.choose,(book h).choose_spec,hm.choose_spec⟩

namespace Original
variable (o : Original θ ν)

abbrev order := o.m.gates o.f
abbrev signed := o.m.script o.f

theorem original_captures : Captures o.signed.real := o.capture

/-- This is a statement about two specific finite or short records
after marking. No sequence of names or antichain is an input. -/
def PairStep : Prop := o.signed.Amalgamation

theorem dense_two (h : Hyp (succ ν) θ ν) (hp : o.PairStep) : o.signed.DenseTwo :=
  o.signed.density h o.capture hp

theorem comparable (h : Hyp (succ ν) θ ν) (hp : o.PairStep) : o.order.CC :=
  o.signed.cc h (o.signed.marking h.reg (o.dense_two h hp)) hp

theorem positive (h : Hyp (succ ν) θ ν) (hp : o.PairStep) :
    o.order.Signed ∧ o.order.Size ∧ o.order.Closed ∧ o.order.CC ∧
    Universal o.order.Full (succ ν) o.order.host ∧ Powers o.order.Full (succ ν) θ ν ∧
    Guesses o.order.Full (succ ν) ν (ladderSet (succ ν) ν) := by
  have hc := o.comparable h hp
  exact ⟨o.signed.signed,Gates.size h o.signed.signed,o.order.closed h.reg,hc,
    o.signed.universal h hc (o.signed.scheduled h o.lists (o.m.follows _)),
    Gates.powers h hc,Gates.guesses h hc⟩

theorem locked (h : Hyp Λ θ ν) (hp : o.PairStep) : LockedBlock Λ θ ν := by
  obtain rfl := h.next
  exact ⟨preparation h,negative h,o.order,o.positive h hp⟩
end Original

def chosen (h : Hyp Λ θ ν) : Original θ ν := original (h.next ▸ h : Hyp (succ ν) θ ν)

/-- Fully instantiated remaining producer type. -/
def CleanPairLemma : Prop := ∀ (Λ θ ν : Cardinal.{u}) (h : Hyp Λ θ ν), (chosen h).PairStep

theorem locked_block_of_pair_step (h : Hyp Λ θ ν) (hp : (chosen h).PairStep) :
    LockedBlock Λ θ ν := (chosen h).locked h hp

/-- Conditional whole numbered theorem. -/
theorem uni_locked_block (pairStep : CleanPairLemma.{u}) :
    ∀ Λ θ ν : Cardinal.{u}, Hyp Λ θ ν → LockedBlock Λ θ ν :=
  fun Λ θ ν h => locked_block_of_pair_step h (pairStep Λ θ ν h)

end IU1635
