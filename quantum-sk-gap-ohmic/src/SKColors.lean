module
public import SKForestLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
def colors (S : Finset (Fin n)) (ps : List (Pair n)) (c : Fin n → Fin n) :=
  (∀ i ∈ S, c i = i) ∧ (∀ e ∈ ps, c e.val.1 = c e.val.2)

theorem unchanged {S : Finset (Fin n)} {ps : List (Pair n)} {c d : Fin n → Fin n}
    (h : colors S ps c) (he : ∀ i ∈ reached S ps, d i = c i) : colors S ps d := by
  constructor
  · exact fun i hi => (he _ (reach_roots S ps hi)).trans (h.1 i hi)
  · intro e m
    obtain ⟨l,r⟩ := reaches_bond S m
    rw [he _ l,he _ r,h.2 e m]

theorem color_step {S : Finset (Fin n)} {ps : List (Pair n)} {c : Fin n → Fin n}
    (h : colors S ps c) {e : Pair n} (he : c e.val.1 = c e.val.2) :
    colors S (e::ps) c := by
  refine ⟨h.1,fun a m => ?_⟩
  rcases List.mem_cons.mp m with w|w
  · subst a;exact he
  · exact h.2 a w

theorem forest_colors {S : Finset (Fin n)} {ps : List (Pair n)}
    (h : growing S ps) : ∃ c, colors S ps c := by
  induction ps with
  | nil => exact ⟨id,fun _ _ => rfl,by simp⟩
  | cons e ps ih =>
    rw [growing] at h
    obtain ⟨c,hc⟩ := ih h.1
    have ne : e.val.1 ≠ e.val.2 := e.property.ne
    rcases h.2 with he|hl|hr
    · exact ⟨c,color_step hc (hc.2 e he)⟩
    · let d := Function.update c e.val.1 (c e.val.2)
      have hd : colors S ps d := unchanged hc (fun i hi =>
        Function.update_of_ne (show i ≠ e.val.1 from fun w => hl (w ▸ hi)) _ _)
      exact ⟨d,color_step hd (by simp [d,ne.symm])⟩
    · let d := Function.update c e.val.2 (c e.val.1)
      have hd : colors S ps d := unchanged hc (fun i hi =>
        Function.update_of_ne (show i ≠ e.val.2 from fun w => hr (w ▸ hi)) _ _)
      exact ⟨d,color_step hd (by simp [d,ne])⟩

theorem reach_color {S T : Finset (Fin n)} {ps qs : List (Pair n)} {c : Fin n → Fin n}
    (h : colors S ps c) (ht : T ⊆ S) (hp : qs ⊆ ps) (hu : rooted T qs) :
    ∀ i ∈ reached T qs, c i ∈ T := by
  induction qs with
  | nil =>
    intro i hi
    change i ∈ T at hi
    rw [h.1 _ (ht hi)];exact hi
  | cons e qs ih =>
    rw [rooted] at hu
    have u := ih (fun _ m => hp (List.mem_cons_of_mem _ m)) hu.1
    have eq := h.2 e (hp List.mem_cons_self)
    have m : c e.val.1 ∈ T := hu.2.elim (u _) (fun w => eq.symm ▸ u _ w)
    intro i hi
    simp only [reached,Finset.mem_insert] at hi
    rcases hi with w|w|w
    · subst i;exact m
    · subst i;rw [← eq];exact m
    · exact u _ w

theorem separate_blocks {S T R : Finset (Fin n)} {ps qs rs : List (Pair n)}
    (h : growing S ps) (ht : T ⊆ S) (hr : R ⊆ S) (hd : Disjoint T R)
    (hq : qs ⊆ ps) (hs : rs ⊆ ps) (hu : rooted T qs) (hv : rooted R rs) :
    Disjoint (reached T qs) (reached R rs) := by
  obtain ⟨c,hc⟩ := forest_colors h
  exact Finset.disjoint_left.mpr fun i hi hj =>
    Finset.disjoint_left.mp hd (reach_color hc ht hq hu i hi) (reach_color hc hr hs hv i hj)

-- REPORTS
end SK
end
end
#check SK.unchanged
#print axioms SK.unchanged
#check SK.color_step
#print axioms SK.color_step
#check SK.forest_colors
#print axioms SK.forest_colors
#check SK.reach_color
#print axioms SK.reach_color
#check SK.separate_blocks
#print axioms SK.separate_blocks
