import MBV.Frame1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal EastonGround EastonBV EastonBV.Name

/-- Disjoint union of the candidate neighborhood graphs, on the original
stage. The Boolean assignment in a block retains its entire context. -/
theorem blocks_on_stage {P I W : Type u} [Preorder P] (hinf : ℵ₀ ≤ #W) (hw : #I ≤ #W)
    (K : I → BooleanSimpleGraph (PosetRO P) W) :
    ∃ D : BooleanSimpleGraph (PosetRO P) W, ∀ (i : I) (G : BooleanSimpleGraph (PosetRO P) W)
      (c : PosetRO P) (f : W → W → PosetRO P), MapAt c G (K i) f → ∃ g, MapAt c G D g := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨⟨fun _ _ => ⊥,fun _ _ => rfl,fun _ => rfl⟩,fun i => isEmptyElim i⟩
  obtain ⟨i₀⟩ := hI
  have size : #(I × W) = #W := by
    apply le_antisymm
    · simp only [mk_prod,Cardinal.lift_id]
      exact (mul_le_mul' hw (le_refl #W)).trans_eq ((mul_eq_max hinf hinf).trans (max_self _))
    · exact mk_le_of_injective (f := fun x : W => (i₀,x)) (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨e⟩ := Cardinal.eq.1 size
  let E (a b : I × W) := if a.1 = b.1 then (K a.1).bit a.2 b.2 else ⊥
  let T : BooleanSimpleGraph (PosetRO P) (I × W) := by
    refine ⟨E,?_,fun a => by simp [E,(K a.1).loopless]⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    rcases eq_or_ne i j with rfl|h
    · simp only [E,ite_eq_left rfl]
      exact (K i).symm x y
    · simp only [E,ite_eq_right h,ite_eq_right (Ne.symm h)]
  refine ⟨T.relabel e.symm,?_⟩
  intro i G c f hf
  let F (x : W) (a : I × W) := if a.1 = i then f x a.2 else ⊥
  refine ⟨fun x a => F x (e.symm a),?_,?_,?_,?_⟩
  · intro x
    apply (hf.total x).trans
    refine iSup_le fun z => le_iSup_of_le (e (i,z)) ?_
    simp [F]
  · intro x a b h
    by_cases ha : (e.symm a).1 = i
    · by_cases hb : (e.symm b).1 = i
      · have ne : (e.symm a).2 ≠ (e.symm b).2 :=
          fun he => h (e.symm.injective (Prod.ext (ha.trans hb.symm) he))
        simpa only [F,ite_eq_left ha,ite_eq_left hb] using hf.unique x _ _ ne
      · simp [F,hb]
    · simp [F,ha]
  · intro x y a h
    by_cases ha : (e.symm a).1 = i
    · simpa only [F,ite_eq_left ha] using hf.inj x y (e.symm a).2 h
    · simp [F,ha]
  · intro x y a b
    by_cases ha : (e.symm a).1 = i
    · by_cases hb : (e.symm b).1 = i
      · have hE : (T.relabel e.symm).bit a b = (K i).bit (e.symm a).2 (e.symm b).2 := by
          change E (e.symm a) (e.symm b) = _
          simp [E,ha,hb]
        rw [hE]
        simpa only [F,ite_eq_left ha,ite_eq_left hb] using hf.signs x y (e.symm a).2 (e.symm b).2
      · simp [F,hb]
    · simp [F,ha]

#print axioms blocks_on_stage
end MixedBV
end
