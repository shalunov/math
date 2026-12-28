import IU1772CeilingProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

variable {Q : InternalForcing M} {G : Set P.Conditions} {m k' : Nat}


def left := pair (∅ : ZFSet.{u}) ∅
def right := pair (∅ : ZFSet.{u}) {∅}
def Wide (x : ZFSet.{u}) := (∅ : ZFSet.{u}) ∈ x ∧ left ∈ x ∧ right ∈ x
def Deep : Nat → ZFSet.{u} → Prop
  | 0, x => Wide x
  | k+1, x => Wide x ∧ ∃ y ∈ x, Deep k y

theorem not_empty_pair : pair x y ≠ ∅ := by
  intro e
  have h : ({x} : ZFSet.{u}) ∈ pair x y := mem_pair.mpr (.inl rfl)
  exact notMem_empty _ (e ▸ h)

theorem left_right : left.{u} ≠ right := by
  intro e
  have k : (∅ : ZFSet.{u}) = {∅} := (pair_inj.mp e).2
  have m : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
  rw [← k] at m
  exact notMem_empty _ m

theorem deep_wide (h : Deep m x) : Wide x := by
  cases m with
  | zero => exact h
  | succ _ => exact h.1

theorem lower (h : Deep (m+1) x) : Deep m x := by
  induction m generalizing x with
  | zero => exact h.1
  | succ m ih =>
    obtain ⟨w,y,l,k⟩ := h
    exact ⟨w,y,l,ih k⟩

theorem at_most_two (u : a ∈ ({x,y} : ZFSet.{u})) (v : b ∈ ({x,y} : ZFSet.{u}))
    (w : c ∈ ({x,y} : ZFSet.{u})) : a = b ∨ a = c ∨ b = c := by
  rcases mem_pair.mp u with rfl|rfl <;> rcases mem_pair.mp v with rfl|rfl <;>
    rcases mem_pair.mp w with rfl|rfl <;> simp

theorem thin_two : ¬ Wide ({x,y} : ZFSet.{u}) := by
  rintro ⟨u,v,w⟩
  exact (at_most_two u v w).elim (fun e => not_empty_pair e.symm)
    (fun k => k.elim (fun e => not_empty_pair e.symm) left_right)

theorem thin_value : ¬ Wide (val P G ({x,y} : ZFSet.{u})) := by
  rintro ⟨u,v,w⟩
  obtain ⟨a,_,p,_,h⟩ := (mem_val P G _ _).mp u
  obtain ⟨b,_,q,_,k⟩ := (mem_val P G _ _).mp v
  obtain ⟨c,_,r,_,l⟩ := (mem_val P G _ _).mp w
  rcases at_most_two p q r with e|e|e
  · exact not_empty_pair (k.trans ((congrArg (val P G) (pair_inj.mp e).1.symm).trans h.symm))
  · exact not_empty_pair (l.trans ((congrArg (val P G) (pair_inj.mp e).1.symm).trans h.symm))
  exact left_right (k.trans ((congrArg (val P G) (pair_inj.mp e).1).trans l.symm))

def Quiet (P : InternalForcing M) (G : Set P.Conditions) (m : Nat) (x : ZFSet.{u}) : Prop :=
  (¬ Deep m x) ∧ (¬ Deep m (val P G x)) ∧ ∀ y ∈ x, Quiet P G m y
termination_by x

end MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
end
