import Lipecki.Signed

/-! On the original subsets of the naturals the charge reads an event by its
unique representing clopen. The resulting set functions are finitely additive. -/
open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

variable {Z : Type*} [TopologicalSpace Z] {A : Set (Set ℕ)}

def event (e : Clopens Z ≃o ↥A) (μ : Charge Z) (U : ↥A) := μ (flag (e.symm U))

theorem event_continuous (e : Clopens Z ≃o ↥A) (U : ↥A) :
    Continuous (fun μ => event e μ U) := WeakDual.eval_continuous _

theorem event_nonneg (e : Clopens Z ≃o ↥A) (μ : Charge Z) (h : Positive μ) (U : ↥A) :
    0 ≤ event e μ U := h _ (flag_nonneg _)

def Additive (l : IsSetAlgebra A) (m : ↥A → ℝ) :=
  m ⟨∅,l.empty_mem⟩ = 0 ∧ ∀ U V : ↥A, Disjoint U.1 V.1 →
    m ⟨U.1 ∪ V.1,l.union_mem U.2 V.2⟩ = m U + m V

theorem event_additive (l : IsSetAlgebra A) (e : Clopens Z ≃o ↥A)
    (a : ℕ → Z) (v : ∀ U, (e U).val = a ⁻¹' (U : Set Z)) (μ : Charge Z) :
    Additive l (event e μ) := by
  have t (U : ↥A) : a ⁻¹' (e.symm U : Set Z) = U.1 := by rw [←v,e.apply_symm_apply]
  have b : e.symm ⟨∅,l.empty_mem⟩ = ⊥ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (by rw [v,Clopens.coe_bot,preimage_empty])
  constructor
  · unfold event
    rw [b,show flag (⊥ : Clopens Z) = 0 from by ext; exact flag_zero (U:=⊥) (fun h => h),map_zero]
  intro U V d
  have j : e.symm ⟨U.1 ∪ V.1,l.union_mem U.2 V.2⟩ = e.symm U ⊔ e.symm V := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (by rw [v,Clopens.coe_sup,preimage_union,t,t])
  have i : e.symm U ⊓ e.symm V = ⊥ := by
    apply e.injective
    apply Subtype.ext
    rw [v,v,Clopens.coe_inf,preimage_inter,t,t,Clopens.coe_bot,preimage_empty,
        disjoint_iff_inter_eq_empty.mp d]
  have f : flag (e.symm U ⊔ e.symm V) = flag (e.symm U) + flag (e.symm V) := by
    ext z
    rw [ContinuousMap.add_apply]
    by_cases h : z ∈ e.symm U
    · have k : z ∉ e.symm V := by
        intro g
        have l : z ∈ e.symm U ⊓ e.symm V := ⟨h,g⟩
        rw [i] at l
        exact l
      rw [flag_one (U:=e.symm U ⊔ e.symm V) (.inl h),flag_one h,flag_zero k,add_zero]
    by_cases k : z ∈ e.symm V
    · rw [flag_one (U:=e.symm U ⊔ e.symm V) (.inr k),flag_zero h,flag_one k,zero_add]
    rw [flag_zero (U:=e.symm U ⊔ e.symm V) (fun t => t.elim h k),flag_zero h,flag_zero k,zero_add]
  unfold event
  rw [j,f,map_add]

theorem small_additive (μ : Charge X) : Additive small_algebra (event stone_X μ) :=
  event_additive _ _ point (fun _ => rfl) μ

theorem large_additive (ν : Charge S) : Additive large_algebra (event stone_S ν) :=
  event_additive _ _ atom (fun _ => rfl) ν

def Agrees (μ : Charge X) (ν : Charge S) :=
  ∀ A : ↥small, event stone_S ν ⟨A.1,inclusion A.2⟩ = event stone_X μ A

theorem flag_pull (U : Clopens X) : flag (pull U) = (flag U).comp p := by
  ext z
  rw [ContinuousMap.comp_apply]
  by_cases h : p z ∈ U
  · rw [flag_one (U:=pull U) h,flag_one h]
  rw [flag_zero (U:=pull U) h,flag_zero h]

theorem agrees_iff (μ : Charge X) (ν : Charge S) : Agrees μ ν ↔ Extends p μ ν := by
  constructor
  · intro h U
    have g := h (stone_X U)
    unfold event at g
    rw [←inclusion_stone,stone_S.symm_apply_apply,stone_X.symm_apply_apply,flag_pull] at g
    exact g
  intro h A
  let U := stone_X.symm A
  have v : stone_S.symm ⟨A.1,inclusion A.2⟩ = pull U := by
    apply stone_S.injective
    rw [stone_S.apply_symm_apply,inclusion_stone]
    unfold U
    rw [stone_X.apply_symm_apply]
  unfold event
  rw [v,flag_pull]
  exact h _

theorem even_event (ν : Charge S) : event stone_S ν ⟨evens,even_large⟩ = ν evenTest := by
  have h : stone_S.symm ⟨evens,even_large⟩ = ⟨_,even_clopen⟩ :=
    stone_S.symm_apply_eq.mpr (Subtype.ext even_trace.symm)
  unfold event
  rw [h]
  rfl

theorem no_even_limit (ν : ℕ → Charge S) (v : ∀ n, Positive (ν n))
    (a : ∀ n, Agrees (dirac (point n)) (ν n)) :
    ¬∃ l : ℝ, Tendsto (fun n => event stone_S (ν n) ⟨evens,even_large⟩) atTop (𝓝 l) := by
  simp only [even_event]
  exact no_convergent_lifts _ v (fun n => (agrees_iff _ _).mp (a n))

theorem literal_answer :
    ¬∃ T : Charge X →L[ℝ] Charge S, ∀ μ, Positive μ → Positive (T μ) ∧ Agrees μ (T μ) := by
  rintro ⟨T,v⟩
  exact lipecki_negative ⟨T,fun μ h => ⟨(v _ h).1,(agrees_iff _ _).mp (v _ h).2⟩⟩

end Lipecki
