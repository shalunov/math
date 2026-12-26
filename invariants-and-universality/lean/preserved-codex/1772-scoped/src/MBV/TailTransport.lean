import MBV.TailNumber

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

/-- Apply the frozen host decoder once with the entire roster. Its
receiving index (host, root image) is common to all tail entries. -/
theorem NamedValCover.tail_transport {P J : Type u} [Preorder P] {c : PosetRO P}
    {l : Levels ρ} {α : Ordinal.{u}} (h : NamedValCover l J c)
    (hr : ρ.IsSingular) (he : ℵ_ α = ρ) (hk : α.card + ℵ₀ < k) (hρ : k < ρ) (s : Bool) :
    TupleCover P (J × DeltaCount.Stage ρ) (@entry ρ k s) c := by
  have hi := tail_size (k := k) (s := s) he
  exact h.cofinal_tuple hr entry (hi.trans_lt (hk.trans hρ)) (fun _ => aleph0_le_aleph _)
    (fun i => i.property.2.1) (fun i => (hi.trans hk.le).trans i.property.1)

/-- The ρ possible root images can be absorbed for large families.
For a family of size at most ρ the same tuple instead forces boundedness. -/
theorem Mixed.tail_le_cover (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (hr : ρ.IsSingular) (hn : ℵ_ ρ.ord ≠ ρ) {l : Levels ρ} {J : Type u}
    {c : PosetRO (ProductOrder d)} (hc : c ≠ ⊥) (cov : NamedValCover l J c) (s : Bool) :
    tailNumber ρ s c ≤ #J := by
  classical
  obtain ⟨α,he,hθ⟩ := nonfixed_index hr hn
  have hk := hr.isSuccLimit.succ_lt hθ
  have tup := cov.tail_transport hr he (lt_succ _) hk s
  have hm : #(J × DeltaCount.Stage ρ) = #J * ρ := by
    simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
  rcases le_or_gt (#J) ρ with small | large
  · have small' : #(J × DeltaCount.Stage ρ) ≤ ρ := hm.trans_le
      ((mul_le_mul' small le_rfl).trans_eq ((mul_eq_max hr.aleph0_le hr.aleph0_le).trans (max_self _)))
    have bounded : ¬ BadCofinal A S ρ := fun bad =>
      h.tail_obstruction hκ hr bad hk s small' hc tup
    rw [h.tail_number hκ hr s hc,ite_eq_right bounded]
    obtain ⟨j,_⟩ := tup.nonempty hc
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨j⟩)
  exact (tup.bound hk).trans_eq (hm.trans
    ((mul_eq_max (hr.aleph0_le.trans large.le) hr.aleph0_le).trans (max_eq_left large.le)))

/-- C ≤ v on each live context, for both rosters. -/
theorem Mixed.tail_le_val (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (hr : ρ.IsSingular) (hn : ℵ_ ρ.ord ≠ ρ) (l : Levels ρ)
    {c : PosetRO (ProductOrder d)} (hc : c ≠ ⊥) (s : Bool) :
    tailNumber ρ s c ≤ namedValNumber l c := by
  have bank := ordinary_bank (A := A) hκ d gch ρ hr.aleph0_le
    (fun i e => hr.not_isRegular (e ▸ A.regular i))
  obtain ⟨J,_,cov⟩ := bank.named_val_upper hr.aleph0_le l
  unfold namedValNumber
  have hit : #J ∈ {a | ∃ M : Type u, #M = a ∧ NamedValCover l M c} := ⟨J,rfl,cov.restrict le_top⟩
  apply le_csInf ⟨_,hit⟩
  rintro _ ⟨K,rfl,cover⟩
  exact h.tail_le_cover hκ hr hn hc cover s

#print axioms NamedValCover.tail_transport
#print axioms Mixed.tail_le_cover
#print axioms Mixed.tail_le_val
end MixedBV
end
