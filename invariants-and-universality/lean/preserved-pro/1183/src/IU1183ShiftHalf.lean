module
public import IU1183ShiftExpand
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

namespace Shift
abbrev Tip (H : Type u) [Zero H] :=
  {p : ℝ × H // 0 < p.1 ∨ p.1 = 0 ∧ p.2 = 0}

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Splitting H)

namespace Splitting
def openTip (p : Depth × H) : H × Tip H :=
  ((L.expand p.1 p.2).1,⟨(p.1.val,(L.expand p.1 p.2).2),by
    rcases p.1.property.eq_or_lt with h | h
    · exact Or.inr ⟨h.symm,congrArg Prod.snd (L.expand_zero h.symm p.2)⟩
    · exact Or.inl h⟩)

theorem bijective_openTip : Bijective L.openTip := by
  constructor
  · rintro ⟨s,x⟩ ⟨t,y⟩ h
    have hs : s = t := Subtype.ext (congrArg (fun p : H × Tip H => p.2.val.1) h)
    subst t
    have hh : L.expand s x = L.expand s y := Prod.ext (by have ht := congrArg Prod.fst h; exact ht)
      (congrArg (fun p : H × Tip H => p.2.val.2) h)
    have hd := (L.expand_bounds s x y).2
    rw [hh,dist_self,mul_zero] at hd
    exact Prod.ext rfl (dist_le_zero.mp hd)
  · rintro ⟨x,⟨⟨s,y⟩,h⟩⟩
    have hh : 0 < s ∨ s = 0 ∧ y = 0 := h
    rcases hh with h | ⟨rfl,rfl⟩
    · let t : Depth := ⟨s,h.le⟩
      obtain ⟨q,hq⟩ := L.expand_surj (s := t) h (x,y)
      exact ⟨(t,q),Prod.ext (by have hu := congrArg Prod.fst hq; exact hu)
        (Subtype.ext (Prod.ext rfl (by have hu := congrArg Prod.snd hq; exact hu)))⟩
    · let t : Depth := ⟨0,le_rfl⟩
      have hq := L.expand_zero (s := t) rfl x
      exact ⟨(t,x),Prod.ext (by have hu := congrArg Prod.fst hq; exact hu)
        (Subtype.ext (Prod.ext rfl (by have hu := congrArg Prod.snd hq; exact hu)))⟩

/-- A single norm estimate proves inverse continuity at positive depth
and at the zero-depth fiber where the extra coordinate must vanish. -/
theorem continuous_invert {T : Type v} [TopologicalSpace T] {u : T → Depth × H}
    (ho : Continuous (L.openTip ∘ u)) : Continuous u := by
  have ht : Continuous fun t => (u t).1 :=
    ((continuous_subtype_val.comp ho.snd).fst).subtype_mk _
  have he : Continuous fun t => L.expand (u t).1 (u t).2 :=
    ho.fst.prodMk (continuous_subtype_val.comp ho.snd).snd
  have hx : Continuous fun t => (u t).2 := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hq : Continuous fun t => L.expand (u t).1 (u p).2 :=
      L.continuous_expand.comp (ht.prodMk continuous_const)
    have hh := ((continuous_const (y := (2:ℝ))).mul (he.dist hq)).tendsto p
    change Tendsto _ _ (𝓝 (2 * dist (L.expand (u p).1 (u p).2) (L.expand (u p).1 (u p).2))) at hh
    rw [dist_self,mul_zero] at hh
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun t => (L.expand_bounds (u t).1 (u t).2 (u p).2).2) hh)
  exact ht.prodMk hx

def splitHomeo : (Depth × H) ≃ₜ H × Tip H where
  toEquiv := Equiv.ofBijective L.openTip L.bijective_openTip
  continuous_toFun := L.continuous_expand.fst.prodMk
    (((continuous_subtype_val.comp continuous_fst).prodMk L.continuous_expand.snd).subtype_mk _)
  continuous_invFun := by
    apply L.continuous_invert
    let e := Equiv.ofBijective L.openTip L.bijective_openTip
    exact continuous_id.congr (fun x => (e.apply_symm_apply x).symm)

end Splitting
end Shift

/-- Re-coordinate the half-space with complete control on the collar:
height is unchanged, the boundary is sent to the zero extra coordinate,
and every pair of Hilbert coordinates is admitted at positive height. -/
theorem half_split (I : Type u) [Infinite I] :
    ∃ e : (Set.Ici (0:ℝ) × ℓ²(I,ℝ)) ≃ₜ (ℓ²(I,ℝ) ×
      {p : ℝ × ℓ²(I,ℝ) // 0 < p.1 ∨ p.1 = 0 ∧ p.2 = 0}),
      (∀ h, e (⟨0,le_rfl⟩,h) = (h,⟨(0,0),Or.inr ⟨rfl,rfl⟩⟩)) ∧
      ∀ p, (e p).2.val.1 = p.1.val := by
  obtain ⟨L⟩ := Shift.splitting I
  refine ⟨L.splitHomeo,fun h => ?_,fun _ => rfl⟩
  have hq := L.expand_zero (s := ⟨0,le_rfl⟩) rfl h
  exact Prod.ext (by have hu := congrArg Prod.fst hq; exact hu) (Subtype.ext (Prod.ext rfl (by have hu := congrArg Prod.snd hq; exact hu)))

#print axioms half_split
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

