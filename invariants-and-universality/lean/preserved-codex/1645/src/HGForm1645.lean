import GroundTest1645
import JointGroupsCyclicSizeExact
import JointGroupsPairingDepthExact
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.ULift

/-! A family of pairings on fixed carriers. The two direct sums and
    the central cyclic coordinate stay fixed as the table varies.
    The public cyclic-sum construction evaluates each coefficient. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.HG
open Cardinal IU1631 IU.Root.Ch17.JointGroups
open scoped DirectSum Classical
universe u
variable {a : Cardinal.{u}} {m : ℕ}

abbrev Vec (a : Cardinal.{u}) (m : ℕ) := ⨁ _ : Color a, IntCyclic m
abbrev C (m : ℕ) := ULift.{u} (ZMod m)
abbrev X (a : Cardinal.{u}) (m : ℕ) := Vec a m × Vec a m × C.{u} m

def key (i j : Color a) : GTKey a := fun k => if k.down = 0 then i else j

theorem key_eta (x : GTKey a) : key (x ⟨0⟩) (x ⟨1⟩) = x := by
  funext k
  rcases k with ⟨k⟩
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> simp [key]

def mark (m : ℕ) (σ : GTBits a) (i j : Color a) : C.{u} m :=
  if σ (key i j) then 0 else ⟨1⟩

def form (m : ℕ) (σ : GTBits a) : Vec a m →+ Vec a m →+ C.{u} m :=
  formsOnCyclicSums (fun _ => m) (fun _ => m) (mark m σ)

theorem annihilate (z : C.{u} m) : m • z = 0 := by
  apply ULift.ext
  change m • z.down = (0 : ZMod m)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem size (ha : ℵ₀ ≤ a) (hm : 2 ≤ m) : #(X a m) ≤ a := by
  have hv : #(Vec a m) ≤ a := cyclicSum_card_le _ ha (mk_ord_toType a).le
  let _ : NeZero m := ⟨by omega⟩
  have hc : #(C.{u} m) ≤ a := Cardinal.mk_le_aleph0.trans ha
  simp only [X, mk_prod, lift_id]
  exact (mul_le_mul' hv ((mul_le_mul' hv hc).trans_eq (mul_eq_self ha))).trans_eq
    (mul_eq_self ha)

def Local (f : GTBits a → C.{u} m) : Prop :=
  ∃ s : Finset (GTKey a), ∀ σ τ, (∀ i ∈ s, σ i = τ i) → f σ = f τ

theorem Local.plus {f g : GTBits a → C.{u} m} (hf : Local f) (hg : Local g) :
    Local (fun σ => f σ + g σ) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨s ∪ t, fun σ τ h => ?_⟩
  exact congrArg₂ (· + ·) (hs σ τ fun i hi => h i (Finset.mem_union_left _ hi))
    (ht σ τ fun i hi => h i (Finset.mem_union_right _ hi))

theorem form_single (σ : GTBits a) (i j : Color a) (x y : IntCyclic m) :
    form m σ (DirectSum.of _ i x) (DirectSum.of _ j y) =
      cyclicPair m m (mark m σ i j) x y := by
  unfold form formsOnCyclicSums
  rw [DirectSum.toAddMonoid_of]
  change DirectSum.toAddMonoid (fun k => cyclicPair m m (mark m σ i k) x)
    (DirectSum.of _ j y) = _
  rw [DirectSum.toAddMonoid_of]

/-- Finite dependence follows by induction on direct sums, with no
    restriction on the cardinality of the two index sets. -/
theorem local_form (x y : Vec a m) : Local (fun σ => form m σ x y) := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, fun σ τ _ => by simp⟩
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => exact ⟨∅, fun σ τ _ => by simp⟩
    | of j y =>
      refine ⟨{key i j}, fun σ τ h => ?_⟩
      simp only [form_single,mark,h _ (Finset.mem_singleton_self _)]
    | add y z hy hz =>
      simp only [map_add]
      exact Local.plus hy hz
  | add x z hx hz =>
    simp only [map_add, AddMonoidHom.add_apply]
    exact Local.plus hx hz

theorem form_basis (σ : GTBits a) (i j : Color a) :
    form m σ (DirectSum.of _ i (intCyclicOne m)) (DirectSum.of _ j (intCyclicOne m)) =
      mark m σ i j := by
  unfold form
  rw [formsOnCyclicSums_generator]
  have hk : (m : ℤ) • mark m σ i j = 0 := by rw [natCast_zsmul, annihilate]
  simp [clippedValue, hk]

theorem mark_zero (hm : 2 ≤ m) (σ : GTBits a) (x : GTKey a) :
    mark m σ (x ⟨0⟩) (x ⟨1⟩) = 0 ↔ σ x = true := by
  have hn : (1 : ZMod m) ≠ 0 := by
    intro h
    have hd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h)
    exact (by omega : m ≠ 1) (Nat.dvd_one.mp hd)
  have hn' : (⟨(1 : ZMod m)⟩ : C.{u} m) ≠ 0 := fun h => hn (congrArg ULift.down h)
  unfold mark
  rw [key_eta]
  cases σ x <;> simp [hn']

end IU1645.HG
end

#print axioms IU1645.HG.local_form
#print axioms IU1645.HG.form_basis
