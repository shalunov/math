import FaceMiss1794
import IU1637Cohen

/-! The countable name count on §16.3.7's ordinary Add(ω,κ).
The jump spectrum of §16.4.5 is a separate result. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1637Cohen EastonBV EastonBV.Name EastonGround
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- The remaining direction in the count of real names needs only an
injection of the κ ground indices into the named reals. -/
theorem count_reals (hk : ℵ₀ ≤ κ) (hω : κ ^ ℵ₀ = κ) (ht : IU1631.Result B κ)
    (r : Color κ → Name B) (hr : ∀ i, sub (r i) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) = ⊤)
    (hd : ∀ i j, i ≠ j → beq (r i) (r j) = ⊥) : Power.Exact B ℵ₀ κ := by
  refine Power.exact_of_codes hk (ht.cardinals _ le_rfl) ?_ r hr hd
  rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
  exact (power_le_power_right ht.size).trans_eq hω

abbrev CohenAlgebra (κ : Cardinal.{u}) := PosetRO (AddPoset ℵ₀ κ)

theorem count_finite (hk : ℵ₀ ≤ κ) : #(AddPoset ℵ₀ κ) ≤ κ := by
  classical
  let A := Carrier κ × Carrier ℵ₀
  have hfin (p : AddPoset ℵ₀ κ) : p.graph.Finite := by
    have hinj : Set.InjOn Prod.fst p.graph := by
      rintro ⟨x,b⟩ hb ⟨y,c⟩ hc (hxy : x = y)
      subst y
      exact Prod.ext rfl (p.functional hb hc)
    have hl := (mk_image_eq_of_injOn Prod.fst p.graph hinj).symm.trans_lt p.small
    exact Set.finite_coe_iff.mp (lt_aleph0_iff_finite.mp hl)
  let f : AddPoset ℵ₀ κ → Finset (A × Bool) := fun p => (hfin p).toFinset
  have hinj : Function.Injective f := by
    intro p q he
    apply graph_ext
    simpa only [f, Set.Finite.coe_toFinset] using congrArg (fun s : Finset (A × Bool) =>
      (s : Set (A × Bool))) he
  have ha : #(A × Bool) = κ := by
    simp only [A, Carrier, mk_prod, lift_id, mk_ord_toType, mk_bool, lift_ofNat, lift_uzero]
    rw [mul_eq_left hk hk aleph0_pos.ne', mul_eq_left hk ((show (2 : Cardinal.{u}) < ℵ₀ by simp).le.trans hk) two_ne_zero]
  have : Infinite (A × Bool) := infinite_iff.mpr (hk.trans_eq ha.symm)
  exact (mk_le_of_injective hinj).trans_eq ((mk_finset_of_infinite _).trans ha)

/-- Apply both existing public results at the actual ordinary Cohen forcing. -/
theorem cohen_transfer (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof) :
    IU1631.Result (CohenAlgebra κ) κ := by
  let _ : Nonempty (AddPoset ℵ₀ κ) := ⟨blank le_rfl⟩
  apply (IU1631.exactTransfer κ hs.aleph0_le).2 (AddPoset ℵ₀ κ)
    (chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le) _ (power_aleph0 hs hc)
  exact ⟨Set.univ, Cardinal.mk_univ.le.trans (count_finite hs.aleph0_le),
    fun p => ⟨p,le_rfl,Set.mem_univ _⟩⟩

/-- Receiver for the producer's actual generic reals, with no decoder or
face assertions among the inputs. -/
theorem of_cohen_reals (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (r : Color κ → Name (CohenAlgebra κ)) (hr : ∀ i, sub (r i) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) = ⊤)
    (hd : ∀ i j, i ≠ j → beq (r i) (r j) = ⊥) :
    AllFaces (CohenAlgebra κ) κ (theta κ.ord.cof) := by
  have t := cohen_transfer hs hc
  exact from_transfer hk hs hc t (count_reals hk.aleph0_le (power_aleph0 hs hc) t r hr hd)

open scoped Ordinal

/-- Specialize the size bound to the GCH starting point of §16.4.5. -/
theorem gch_axes (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) :
    let k : Cardinal.{u} := ℵ_ ω₁
    k.IsSingular ∧ k.IsStrongLimit ∧ ℵ₀ < k.ord.cof ∧ theta k.ord.cof = ℵ_ ω := by
  let k : Cardinal.{u} := ℵ_ ω₁
  have hc : k.ord.cof = ℵ₁ := by
    rw [show k = ℵ_ ω₁ from rfl, ord_aleph, Ordinal.cof_omega (isSuccLimit_omega _),
      cof_omega_one]
  have hk : k.IsSingular := by
    refine isSingular_aleph_iff.mpr ⟨isSuccLimit_omega _,?_⟩
    rw [cof_omega_one]
    exact aleph_lt_aleph.mpr (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)
  have hs : k.IsStrongLimit := by
    refine ⟨(aleph0_pos.trans_le hk.aleph0_le).ne',fun {a} ha => ?_⟩
    rcases lt_or_ge a ℵ₀ with h|h
    · exact (isStrongLimit_aleph0.isStrongPrelimit h).trans_le hk.aleph0_le
    · rw [hGCH a h]
      exact hk.isSuccLimit.succ_lt ha
  change k.IsSingular ∧ k.IsStrongLimit ∧ ℵ₀ < k.ord.cof ∧ theta k.ord.cof = ℵ_ ω
  rw [hc]
  exact ⟨hk,hs,aleph0_lt_aleph_one,theta_gch hGCH⟩

theorem jump_receiver (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a)
    (r : Color (ℵ_ ω₁ : Cardinal.{u}) → Name (CohenAlgebra (ℵ_ ω₁ : Cardinal.{u})))
    (hr : ∀ i, sub (r i) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord)) = ⊤)
    (hd : ∀ i j, i ≠ j → beq (r i) (r j) = ⊥) :
    AllFaces (CohenAlgebra (ℵ_ ω₁ : Cardinal.{u})) (ℵ_ ω₁) (ℵ_ ω) := by
  obtain ⟨hk,hs,hc,hθ⟩ := gch_axes hGCH
  rw [← hθ]
  exact of_cohen_reals hk hs hc r hr hd

end IU1794
end
#print axioms IU1794.count_reals
#print axioms IU1794.count_finite
#print axioms IU1794.cohen_transfer
#print axioms IU1794.of_cohen_reals
#print axioms IU1794.gch_axes
#print axioms IU1794.jump_receiver
