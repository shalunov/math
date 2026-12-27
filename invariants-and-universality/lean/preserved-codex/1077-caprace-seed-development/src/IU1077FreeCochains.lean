import IU1077HighestPanel
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

abbrev Panel := Σ e : Edge, E ⧸ e.K
abbrev Form := Panel → ℤ
abbrev Tile := E × Slot
def panel (e : Edge) (g : E) : Panel := ⟨e,QuotientGroup.mk g⟩

theorem panel_eq {e : Edge} {g h : E} :
    panel e g = panel e h ↔ g⁻¹*h ∈ e.K := by
  simp only [panel,Sigma.mk.inj_iff,heq_eq_eq,true_and,QuotientGroup.eq]

theorem panel_type {e d : Edge} {g h : E} (he : panel e g = panel d h) : e = d :=
  congrArg Sigma.fst he

def curl (c : Form) (t : Tile) : ℤ :=
  c (panel .ab t.1) + c (panel (.bc t.2) t.1) - c (panel (.ac t.2) t.1)

theorem Leaf.pulse {F : Tiles} {g i} (h : Leaf F g i) (a : ℤ) :
    ∃ c : Form, ∀ t ∈ F, curl c t = if (g,i) = t then a else 0 := by
  cases h with
  | ab hu =>
    refine ⟨fun p => if panel .ab g = p then a else 0,?_⟩
    rintro ⟨u,j⟩ ht
    have he : panel .ab g = panel .ab u ↔ (g,i) = (u,j) := by
      constructor
      · intro e
        have hx := inv_mul_eq_one.mp (mem_bot.mp (panel_eq.mp e))
        subst u
        rw [hu j ht]
      intro e; cases e; rfl
    have hb : panel .ab g ≠ panel (.bc j) u := fun e => by cases panel_type e
    have hc : panel .ab g ≠ panel (.ac j) u := fun e => by cases panel_type e
    simp only [curl,he,ite_eq_right hb,ite_eq_right hc,add_zero,sub_zero]
  | bc hu =>
    refine ⟨fun p => if panel (.bc i) g = p then a else 0,?_⟩
    rintro ⟨u,j⟩ ht
    have he : panel (.bc i) g = panel (.bc j) u ↔ (g,i) = (u,j) := by
      constructor
      · intro e
        obtain rfl := Edge.bc.inj (panel_type e)
        rw [hu u ht (QuotientGroup.eq.mpr (panel_eq.mp e))]
      intro e; cases e; rfl
    have hb : panel (.bc i) g ≠ panel .ab u := fun e => by cases panel_type e
    have hc : panel (.bc i) g ≠ panel (.ac j) u := fun e => by cases panel_type e
    simp only [curl,he,ite_eq_right hb,ite_eq_right hc,zero_add,sub_zero]
  | ac hu =>
    refine ⟨fun p => if panel (.ac i) g = p then -a else 0,?_⟩
    rintro ⟨u,j⟩ ht
    have he : panel (.ac i) g = panel (.ac j) u ↔ (g,i) = (u,j) := by
      constructor
      · intro e
        obtain rfl := Edge.ac.inj (panel_type e)
        by_cases hm : g⁻¹*u = 1
        · rw [inv_mul_eq_one.mp hm]
        have hf : flip g i = u := by
          rw [flip,← a_nonzero (i := i) (panel_eq.mp e) hm,mul_inv_cancel_left]
        exact (hu (hf.symm ▸ ht)).elim
      intro e; cases e; rfl
    have hb : panel (.ac i) g ≠ panel .ab u := fun e => by cases panel_type e
    have hc : panel (.ac i) g ≠ panel (.bc j) u := fun e => by cases panel_type e
    simp only [curl,he,ite_eq_right hb,ite_eq_right hc,zero_add,zero_sub]
    split <;> simp

theorem curl_add (c d : Form) (x) : curl (c+d) x = curl c x + curl d x := by
  simp only [curl,Pi.add_apply]; ring

/-- Every assignment of integral face defects on a finite set can
be realized by integral cochains on the original edge cosets. -/
theorem realize_curl (f : Tile → ℤ) (F : Tiles) :
    ∃ c : Form, ∀ t ∈ F, curl c t = f t := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · obtain ⟨g,i,hg,hl⟩ := free_panel hn
      obtain ⟨d,hd⟩ := ih _ (Finset.erase_ssubset hg)
      obtain ⟨c,hc⟩ := hl.pulse (f (g,i) - curl d (g,i))
      refine ⟨c+d,fun t ht => ?_⟩
      rw [curl_add,hc t ht]
      split
      · subst t; exact sub_add_cancel _ _
      next h => rw [zero_add,hd t (Finset.mem_erase.mpr ⟨Ne.symm h,ht⟩)]
    exact ⟨0,fun _ ht => (hn ⟨_,ht⟩).elim⟩
end Straight

end
end IU1077.Cap.Development
