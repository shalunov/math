import MBV.TailBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ ρ k : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

/-- Graph side of C (successor flag true), and the version including
all limits (false). Both use final segments of the same product. -/
def tailNumber {P : Type u} [Preorder P] (ρ : Cardinal.{u}) (s : Bool)
    (c : PosetRO P) : Cardinal.{u} :=
  sInf {a | ∃ k < ρ, ∃ J : Type u, #J = a ∧ TupleCover P J (@entry ρ k s) c}

theorem TupleCover.bound {P J : Type u} [Preorder P] {s : Bool} {c : PosetRO P}
    (h : TupleCover P J (@entry ρ k s) c) (hk : k < ρ) :
    tailNumber ρ s c ≤ #J :=
  csInf_le' (s := {a | ∃ r < ρ, ∃ L : Type u, #L = a ∧ TupleCover P L (@entry ρ r s) c})
    ⟨k,hk,J,rfl,h⟩

/-- A simultaneous family at any cut. The coding bound uses a single
ρ-table for the whole tuple, and the ordinary upper bank at ρ. -/
theorem tail_upper (hκ : κ.IsSingular) (g : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) (hr : ρ.IsSingular) (k : Cardinal.{u}) (s : Bool)
    (c : PosetRO (ProductOrder d)) :
    ∃ J : Type u, #J ≤ succ ρ ∧ TupleCover (ProductOrder d) J (@entry ρ k s) c := by
  have bank := ordinary_bank (A := A) hκ d g ρ hr.aleph0_le
    (fun i e => hr.not_isRegular (e ▸ A.regular i))
  have hI : #(CardTail ρ k s) ≤ ρ := (mk_subtype_le _).trans_eq (mk_ord_toType _)
  obtain ⟨J,hJ,cov⟩ := tuple_upper hr.aleph0_le hI entry (fun i => i.property.2.1.le) bank
  exact ⟨J,hJ,cov.restrict le_top⟩

open scoped Classical in
/-- In this product the two computations of the minimum agree, including
on every nonzero Boolean context. The lower bound rules out every cut. -/
theorem Mixed.tail_number (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (hr : ρ.IsSingular) (s : Bool) {c : PosetRO (ProductOrder d)} (hc : c ≠ ⊥) :
    tailNumber ρ s c = if BadCofinal A S ρ then succ ρ else 1 := by
  classical
  have h0 := aleph0_pos.trans_le hr.aleph0_le
  obtain ⟨J,hJ,cov⟩ := tail_upper (A := A) hκ gch d hr 0 s c
  let candidates := {a | ∃ k < ρ, ∃ M : Type u, #M = a ∧ TupleCover (ProductOrder d) M (@entry ρ k s) c}
  have hit : #J ∈ candidates := ⟨0,h0,J,rfl,cov⟩
  by_cases bad : BadCofinal A S ρ
  · rw [ite_eq_left bad]
    refine ((cov.bound h0).trans hJ).antisymm (le_csInf ⟨_,hit⟩ ?_)
    rintro _ ⟨k,hk,K,rfl,hcov⟩
    exact succ_le_of_lt (lt_of_not_ge fun small => h.tail_obstruction hκ hr bad hk s small hc hcov)
  rw [ite_eq_right bad]
  obtain ⟨t,ht,late⟩ := (h.full_graphs hκ).tail_singleton bad
  have up := (late _ (lt_succ t) s c).bound (hr.isSuccLimit.succ_lt ht)
  refine (up.trans_eq mk_punit).antisymm (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨k,_,K,rfl,hcov⟩
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr (hcov.nonempty hc))

theorem Mixed.include_limits (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (hr : ρ.IsSingular) {c : PosetRO (ProductOrder d)} (hc : c ≠ ⊥) :
    tailNumber ρ false c = tailNumber ρ true c :=
  (h.tail_number hκ hr false hc).trans (h.tail_number hκ hr true hc).symm

#print axioms TupleCover.bound
#print axioms tail_upper
#print axioms Mixed.tail_number
#print axioms Mixed.include_limits
end MixedBV
end
