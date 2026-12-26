import Mathlib.SetTheory.Cardinal.Regular

/-! Ground arithmetic for the missing face tables (§17.9.4). -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1794
open Cardinal Ordinal
universe u

/-- Supremum of the finite iterates of power set starting at μ. -/
def theta (μ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ n : ℕ, (fun c : Cardinal.{u} => 2 ^ c)^[n] μ

variable {μ κ : Cardinal.{u}}

theorem stage_lt_theta (μ : Cardinal.{u}) (n : ℕ) :
    (fun c : Cardinal.{u} => 2 ^ c)^[n] μ < theta μ := by
  let f := fun n : ℕ => (fun c : Cardinal.{u} => 2 ^ c)^[n] μ
  have h : f n.succ ≤ theta μ := le_ciSup (f := f) Cardinal.bddAbove_of_small n.succ
  unfold f at h
  rw [Function.iterate_succ_apply'] at h
  exact (Cardinal.cantor _).trans_le h

theorem mu_le_theta (μ : Cardinal.{u}) : μ ≤ theta μ :=
  (stage_lt_theta μ 0).le

theorem theta_strong (hμ : ℵ₀ ≤ μ) : (theta μ).IsStrongLimit := by
  refine ⟨(aleph0_pos.trans_le (hμ.trans (mu_le_theta μ))).ne', ?_⟩
  intro x hx
  unfold theta at hx
  obtain ⟨n,hn⟩ := (lt_ciSup_iff' Cardinal.bddAbove_of_small).mp hx
  have h := stage_lt_theta μ n.succ
  rw [Function.iterate_succ_apply'] at h
  exact (Cardinal.power_le_power_left two_ne_zero hn.le).trans_lt h

theorem theta_lt (hk : κ.IsSingular) (hS : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof) :
    theta κ.ord.cof < κ := by
  unfold theta
  apply Cardinal.lift_iSup_lt_of_lt_cof_ord
  · simpa using hc
  · intro n
    induction n with
    | zero => exact hk.cof_ord_lt
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hS.isStrongPrelimit ih

/-- The graph of a sequence is a small subset of a set of size κ.
Mathlib counts these by bounding their ranges below the initial ordinal. -/
theorem power_aleph0 (hS : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof) :
    κ ^ ℵ₀ = κ := by
  let I := ULift.{u} ℕ
  let A := κ.ord.ToType
  have hI : #I = ℵ₀ := by simp [I]
  have hA : #A = κ := mk_ord_toType _
  have hP : #(I × A) = κ := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, hI, hA]
    exact Cardinal.mul_eq_right hS.aleph0_le hS.aleph0_le aleph0_pos.ne'
  let G : (I → A) → {s : Set (I × A) // #s < (#(I × A)).ord.cof} :=
    fun f => ⟨Set.range (fun i => (i, f i)), by
      rw [hP]
      exact Cardinal.mk_range_le.trans_lt (hI.trans_lt hc)⟩
  have inj : Function.Injective G := by
    intro f g h
    funext i
    have hi : (i, f i) ∈ (G g).val := h ▸ (show (i, f i) ∈ (G f).val from ⟨i,rfl⟩)
    obtain ⟨j,e⟩ := hi
    obtain ⟨rfl,e'⟩ := Prod.mk.inj e
    exact e'.symm
  have h := Cardinal.mk_le_of_injective inj
  rw [mk_subset_mk_lt_cof (by rw [hP]; exact hS.isStrongPrelimit), hP, mk_arrow,
    Cardinal.lift_id, Cardinal.lift_id, hA, hI] at h
  exact h.antisymm (Cardinal.self_le_power _ one_lt_aleph0.le)

/-- Under GCH, the finite stages above ℵ₁ are precisely ℵ₁, ℵ₂, … . -/
theorem theta_gch (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) :
    theta (ℵ₁ : Cardinal.{u}) = ℵ_ ω := by
  have hs (n : ℕ) :
      (fun c : Cardinal.{u} => 2 ^ c)^[n] ℵ₁ = ℵ_ (↑n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hGCH _ (aleph0_le_aleph _),
        succ_aleph, Nat.cast_succ]
  unfold theta
  simp_rw [hs]
  refine le_antisymm (ciSup_le' fun n => aleph_le_aleph.mpr ?_) ?_
  · rw [← Nat.cast_succ]
    exact (natCast_lt_omega0 _).le
  · rw [aleph_limit isSuccLimit_omega0]
    refine ciSup_le' fun i => ?_
    obtain ⟨n,hn⟩ := lt_omega0.mp i.2
    rw [hn]
    exact (aleph_le_aleph.mpr (le_self_add : (n : Ordinal.{u}) ≤ ↑n + 1)).trans
      (le_ciSup (f := fun m : ℕ => ℵ_ ((m : Ordinal.{u}) + 1)) Cardinal.bddAbove_of_small n)

end IU1794
end

#print axioms IU1794.stage_lt_theta
#print axioms IU1794.mu_le_theta
#print axioms IU1794.theta_strong
#print axioms IU1794.theta_lt
#print axioms IU1794.power_aleph0
#print axioms IU1794.theta_gch
