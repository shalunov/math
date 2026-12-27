import D8111Boards
import RelativeZFC824

/-! The ambient ZF membership model has no axiom about its app field.
The relative-model provider uses a Skolem function for unique values.
Only the input structure for that provider gets a new app. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M I : Model.{u}}
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300

namespace Packed

def ambient (M : Model.{u}) : Sets.{u} :=
  { M.toSets with app := IU823FO.read M }

theorem ambient_zf (M : Model.{u}) : Brief824.ZF (ambient M) := by
  refine ⟨M.ext,M.empty_spec,M.pair_spec,M.union_spec,M.power_spec,
    M.infinity,M.foundation,M.separation,M.replacement,?_⟩
  intro f x y e unique
  exact pick_spec (p:=M.atPair f x) e unique

def modelOf {A : Sets.{u}} (h : Brief824.ZF A) : Model.{u} where
  toSets := A
  ext := h.ext
  empty_spec := h.empty_spec
  pair_spec := h.pair_spec
  union_spec := h.union_spec
  power_spec := h.power_spec
  infinity := h.infinity
  foundation := h.foundation
  separation := h.separation
  replacement := h.replacement

/-- Move from the provider's member-closed embedding to the actual
game model. Neither the image nor the outer membership changes. -/
def toGame {A : Sets.{u}} (j : Brief824.Inner A (ambient M)) :
    Inclusion (modelOf j.inside) M where
  map := j.i
  inj := fun _ _ e => j.inj e
  mem := j.mem
  transitive := by
    intro y t v
    obtain ⟨x,e⟩ := j.back y t v
    exact ⟨x,e.symm⟩
  omega := j.omega

def binary (p : Real M) := graphOf (bit p)
theorem bit_read (p : Real M) (i : N M) :
    read M (binary p) i.v = (bit p i).v := by
  have h : Graph (bit p) (binary p) := (bitIn p).graph
  apply pick_spec (p:=M.atPair (binary p) i.v) ((h _).mpr ⟨i,rfl⟩)
  intro z v
  obtain ⟨j,e⟩ := (h _).mp v
  obtain ⟨u,t⟩ := op_inj (M:=M) e
  obtain rfl := N.ext u
  exact t

theorem binary_real (p : Real M) : Brief824.real (ambient M) (binary p) := by
  have h : Graph (bit p) (binary p) := (bitIn p).graph
  change (∀ z, M.mem z (binary p) → ∃ x, M.mem x M.omega ∧
      z = M.ordered x (read M (binary p) x)) ∧
    ∀ x, M.mem x M.omega → M.mem (read M (binary p) x) M.two ∧
      M.atPair (binary p) x (read M (binary p) x)
  constructor
  · intro z v
    obtain ⟨i,e⟩ := (h z).mp v
    exact ⟨i.v,i.ok,by rw [bit_read]; exact e⟩
  intro x v
  let i : N M := ⟨x,v⟩
  rw [show x = i.v from rfl,bit_read]
  refine ⟨?_,(h _).mpr ⟨i,rfl⟩⟩
  change bit p i < S 1
  apply ltS.mpr
  unfold bit
  split
  · exact refl _
  exact zle _

end Packed

end IU8111DC
