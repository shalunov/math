import ExactInternalFaces1794

/-! Recognition of the four collapsed ordinals. Each entry has exactly
its predecessors as members. The traced order for the integers has
order type omega, even when the hull is countable. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


open scoped Ordinal
def PresentedOrdinal (A : SetObj.{u}) (T : Type u) [LinearOrder T] : Prop :=
  ∃ v : T → SetObj.{u}, (∀ x, x ∈ A ↔ ∃ i, x.Equiv (v i)) ∧
    (∀ x i, x ∈ v i ↔ ∃ j, j < i ∧ x.Equiv (v j)) ∧
    ∀ i j, (v i).Equiv (v j) ↔ i = j

theorem ord_monotone (x : Name B) {a b : Ordinal.{u}} (h : a ≤ b) :
    mem x (check (ordPreset a)) ≤ mem x (check (ordPreset b)) := by
  rw [checkedRoster_mem,checkedRoster_mem]
  refine iSup_le fun i => le_iSup_of_le
    (Ordinal.ToType.mk ⟨i.toOrd.val,i.toOrd.property.trans_le h⟩) ?_
  unfold ordLabel Ordinal.ToType.toOrd
  rw [OrderIso.symm_apply_apply]

theorem present (w : WellFounded (@Belongs B _ M G)) (e : Extensional G)
    (r : Roster G κ) (o : Own M (ord B κ)) :
    PresentedOrdinal (collapse w (value G _ o)) (Trace M (Color κ)) := by
  let a (i : Trace M (Color κ)) := value G _ (r.1 i.val i.property)
  have edge (i j : Trace M (Color κ)) : Belongs (a i) (a j) ↔ i < j := by
    change In G (checked B i.val) (checked B j.val) ↔ i.val < j.val
    unfold In checked
    rw [check_ordLabel_mem_exact]
    by_cases h : i.val < j.val
    · rw [ite_eq_left h]
      exact iff_of_true G.top h
    · rw [ite_eq_right h]
      exact iff_of_false G.bot h
  have all (x : World G) : Belongs x (value G _ o) ↔ ∃ i, x = a i := by
    induction x using Quotient.inductionOn with
    | _ v =>
      exact (r.2 _ v.property).trans (exists_congr fun _ => value_eq.symm)
  refine ⟨fun i => collapse w (a i),fun x => ?_,fun x i => ?_,fun i j => ?_⟩
  · rw [collapse_mem]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨i,rfl⟩ := (all _).mp hz
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨a i,(all _).mpr ⟨_,rfl⟩,h⟩
  · rw [collapse_mem]
    constructor
    · rintro ⟨z,hz,h⟩
      have hz' : Belongs z (value G _ o) := by
        induction z using Quotient.inductionOn with
        | _ v => exact G.mono (ord_monotone v.val i.val.toOrd.property.le) hz
      obtain ⟨j,rfl⟩ := (all _).mp hz'
      exact ⟨j,(edge _ _).mp hz,h⟩
    · rintro ⟨j,hj,h⟩
      exact ⟨a j,(edge _ _).mpr hj,h⟩
  · rw [collapse_eq w e]
    exact ⟨fun h => Subtype.ext (ordinal_inj (value_eq.mp h)),fun h => congrArg a h⟩

theorem omega_type (h : Nonempty (Trace M N ≃ ℕ)) :
    Ordinal.type (α := Trace M N) (· < ·) = ω := by
  apply le_antisymm
  · have f : RelEmbedding (α := Trace M N) (β := N) (· < ·) (· < ·) :=
      ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩
    have t : Ordinal.type (α := N.{u}) (· < ·) = ω := (Ordinal.type_toType _).trans (ord_eq_omega0.mpr rfl)
    exact f.ordinal_type_le.trans_eq t
  · obtain ⟨e⟩ := h
    have he : #(Trace M N) = ℵ₀ := by
      rw [← Cardinal.lift_inj.{u,0},Cardinal.lift_aleph0]
      simpa only [Cardinal.mk_nat,Cardinal.lift_aleph0] using Cardinal.lift_mk_eq'.mpr ⟨e⟩
    exact (ord_eq_omega0.mpr he).symm.trans_le (ord_le_type _)


end IU1794.Extension.Internal
end
