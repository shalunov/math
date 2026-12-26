import MBV.BdBranch
import MBV.BdGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
open scoped Classical
namespace Wood
variable {θ : Cardinal.{u}}
local notation "S" => DeltaCount.Stage
local notation "T" => S (succ θ)
local notation "D" => DegCode ρ
local notation "A" => S θ

variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)} {hr : ℵ₀ ≤ ρ}
    (lt : θ < ρ) (r : Rooted G) (O : OrderedStars G hr)
    (L : Layout ρ θ) (M : Bodies P ρ θ)

/-- A table may be arbitrary. Only an unambiguous degree label may
open the copies at a large exit. -/
def gate (i : V) (d : D) : B :=
  query L M i [] (.inl d) ⊓
    (⨆ e : {e : D // d ≠ e}, query L M i [] (.inl e.val))ᶜ

def slot (d : D) (v : V) : Prop := ∃ k, starPos hr d k = v

def allow (i : V) : Branch ρ θ → B
  | .inl a => query L M i [] (.inr a)
  | .inr (v,_) => ⨆ d : {d : D // θ < degValue d ∧ slot (hr := hr) d v}, gate L M i d.val

theorem gate_disjoint (i : V) (d e : D) (ne : d ≠ e) :
    Disjoint (gate L M i d) (gate L M i e) := by
  unfold gate
  exact (disjoint_compl_left (a := ⨆ m : {m : D // d ≠ m}, query L M i [] (.inl m.val))).mono
    inf_le_right (inf_le_left.trans (le_iSup_of_le (⟨e,ne⟩ : {e : D // d ≠ e}) le_rfl))

theorem gate_degree (x i : V) (d : D) :
    mark lt r O L M x i ⊓ starDegree G x d ≤ gate L M i d := by
  let m := mark lt r O L M x i
  have eq (e : D) : m ⊓ starDegree G x e = m ⊓ query L M i [] (.inl e) :=
    (mark_iff lt r O L M (c := m) (x := x) (i := i)).mp le_rfl [] (.inl e)
  refine le_inf ((eq d).le.trans inf_le_right) (le_compl_iff_disjoint_right.mpr ?_)
  apply disjoint_iff_inf_le.mpr
  rw [inf_iSup_eq]
  refine iSup_le fun e => ?_
  rw [inf_right_comm,← eq]
  exact disjoint_iff_inf_le.mp ((degreePart_disjoint (G.bit x) d e.val e.property).symm.mono_left
    inf_le_right)

#print axioms gate_disjoint
#print axioms gate_degree
#check allow
end Wood
end MixedBV
end
