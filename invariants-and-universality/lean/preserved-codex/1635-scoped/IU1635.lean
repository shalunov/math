import IU1635Continue
import IU1635ContinuePower
import IU1635Embedding
import IU1635TailCC
import IU1635Mark
import IU1635Capture

/-! §16.3.5, uni:locked:block. The preparation and (a) are theorems
under Hyp alone. The remaining local step for (b) is stated below.
No local step is postulated. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}


theorem positive_of_producer (h : Hyp (succ ν) θ ν) (hp : Producer θ ν) :
    Positive θ ν := by
  obtain ⟨g,s,hs,hm,ha⟩ := hp
  have hc := s.cc h hm ha
  exact ⟨g,s.signed,Gates.size h s.signed,g.closed h.reg,hc,
    s.universal h hc hs,Gates.powers h hc,Gates.guesses h hc⟩

theorem locked_of_producer (h : Hyp Λ θ ν) (hp : Producer θ ν) :
    LockedBlock Λ θ ν := by
  obtain rfl := h.next
  exact ⟨preparation h,negative h,positive_of_producer h hp⟩

open Gates

/-- For a specific choice of original chains, the remaining two local
statements in the signed proof. They concern individual conditions or
a single clean pair of marked conditions in the recursive order. -/
def LocalSteps (m : Stations θ ν) (f : Stage θ → Bank θ ν) : Prop :=
  (m.script f).DenseTwo ∧ (m.script f).Amalgamation

theorem produce (h : Hyp (succ ν) θ ν) {m : Stations θ ν} {f : Stage θ → Bank θ ν}
    (hf : Lists f) (hp : LocalSteps m f) : Producer θ ν :=
  ⟨m.gates f,m.script f,(m.script f).scheduled h hf (m.follows f),
    (m.script f).marking h.reg hp.1,hp.2⟩

/-- The signed recursion, schedule, original station parameters, source
coverage, size and closure do not depend on the open pair of local steps. -/
theorem construction (h : Hyp (succ ν) θ ν) (mask : Stations.Parameter θ ν) :
    ∃ (f : Stage θ → Bank θ ν) (m : Stations θ ν), Lists f ∧
      m.carries f mask ∧ (m.gates f).Signed ∧ (m.script f).Scheduled ∧
      (m.gates f).Size ∧ (m.gates f).Closed ∧
      (∀ (p : (m.gates f).Full) (i : Stage θ) (x : Stage (succ ν)),
        ∃ q ≤ p, ∃ z : Stage (succ ν), (i,.image x z) ∈ q.val.2.entries) ∧
      (LocalSteps m f → LockedBlock (succ ν) θ ν) := by
  obtain ⟨f,hf⟩ := book h
  obtain ⟨m,hm⟩ := Stations.select f mask h
  let s := m.script f
  exact ⟨f,m,hf,hm,s.signed,s.scheduled h hf (m.follows f),Gates.size h s.signed,
    (m.gates f).closed h.reg,s.source h.reg,fun hp => locked_of_producer h (produce h hf hp)⟩

/-- The exact remaining local construction type. -/
def LocalConstruction (θ ν : Cardinal.{u}) : Prop :=
  ∀ f : Stage θ → Bank θ ν, Lists f → ∃ m : Stations θ ν, LocalSteps m f

/-- Conditional body of the whole locked-row block. -/
theorem locked_block (h : Hyp Λ θ ν) (build : LocalConstruction θ ν) :
    LockedBlock Λ θ ν := by
  obtain rfl := h.next
  obtain ⟨f,hf⟩ := book h
  obtain ⟨m,hm⟩ := build f hf
  exact locked_of_producer h (produce h hf hm)

/-- Closed statement of the target, for reuse as a type. -/
def Statement : Prop := ∀ Λ θ ν : Cardinal.{u}, Hyp Λ θ ν → LockedBlock Λ θ ν

theorem whole_of_local_construction
    (build : ∀ Λ θ ν : Cardinal.{u}, Hyp Λ θ ν → LocalConstruction θ ν) : Statement.{u} :=
  fun Λ θ ν h => locked_block h (build Λ θ ν h)

end IU1635
