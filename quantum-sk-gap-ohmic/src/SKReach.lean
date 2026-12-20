module
public import SKPairing

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
/-- The latest interaction is at the front. -/
noncomputable def reached (S : Finset (Fin n)) : List (Pair n) → Finset (Fin n)
  | [] => S
  | e::ps => insert e.val.1 (insert e.val.2 (reached S ps))

noncomputable def rooted (S : Finset (Fin n)) : List (Pair n) → Prop
  | [] => True
  | e::ps => rooted S ps ∧ (e.val.1 ∈ reached S ps ∨ e.val.2 ∈ reached S ps)

noncomputable def growing (S : Finset (Fin n)) : List (Pair n) → Prop
  | [] => True
  | e::ps => growing S ps ∧ (e ∈ ps ∨ e.val.1 ∉ reached S ps ∨ e.val.2 ∉ reached S ps)

def freshSites (S : Finset (Fin n)) (ps : List (Pair n)) := (reached S ps).card - S.card

theorem reaches_bond (S : Finset (Fin n)) {ps : List (Pair n)} {e : Pair n}
    (h : e ∈ ps) : e.val.1 ∈ reached S ps ∧ e.val.2 ∈ reached S ps := by
  induction ps with
  | nil => simp at h
  | cons a ps ih =>
    rcases List.mem_cons.mp h with h|h
    · subst e;simp [reached]
    · obtain ⟨hl,hr⟩ := ih h
      simp [reached,hl,hr]

theorem reach_roots (S : Finset (Fin n)) (ps : List (Pair n)) : S ⊆ reached S ps := by
  induction ps with
  | nil => exact Finset.Subset.refl _
  | cons e ps ih =>
    rw [reached]
    exact ih.trans ((subset_insert _ _).trans (subset_insert _ _))

theorem touches_add_one {e : Pair n} {U : Finset (Fin n)} (h : e.val.1 ∈ U ∨ e.val.2 ∈ U) :
    (insert e.val.1 (insert e.val.2 U)).card ≤ U.card + 1 := by
  rcases h with h|h
  · rw [insert_eq_of_mem (mem_insert_of_mem h)]
    exact card_insert_le _ _
  · rw [insert_eq_of_mem h]
    exact card_insert_le _ _

theorem rooted_count {S : Finset (Fin n)} {ps : List (Pair n)} (h : rooted S ps) :
    (reached S ps).card ≤ S.card + ps.toFinset.card ∧
    ((reached S ps).card = S.card + ps.toFinset.card → growing S ps) := by
  induction ps with
  | nil => simp [reached,growing]
  | cons e ps ih =>
    rw [rooted] at h
    obtain ⟨a,b⟩ := ih h.1
    rw [reached,List.toFinset_cons,growing]
    by_cases m : e ∈ ps
    · obtain ⟨l,r⟩ := reaches_bond S m
      rw [insert_eq_of_mem (List.mem_toFinset.mpr m),insert_eq_of_mem r,insert_eq_of_mem l]
      exact ⟨a,fun he => ⟨b he,Or.inl m⟩⟩
    · rw [card_insert_of_notMem (mt List.mem_toFinset.mp m)]
      have v := touches_add_one (e := e) h.2
      refine ⟨by omega,fun he => ⟨b (by omega),?_⟩⟩
      by_contra! z
      rw [insert_eq_of_mem z.2.2,insert_eq_of_mem z.2.1] at he
      omega

theorem forest_exponent {S : Finset (Fin n)} {ps ss : List (Pair n)} {r : ℕ}
    (h : rooted S ps) (q : MatchLeaf ps ss r) :
    freshSites S ps ≤ ss.length + r ∧
    (freshSites S ps = ss.length + r →
      growing S ps ∧ ps.toFinset.card = ss.length + r) := by
  have a := leaf_counts q
  have b := rooted_count h
  have c := card_le_card (reach_roots S ps)
  unfold freshSites
  exact ⟨by omega,fun _ => ⟨b.2 (by omega),by omega⟩⟩

-- REPORTS
end SK
end
end
#check SK.reaches_bond
#print axioms SK.reaches_bond
#check SK.reach_roots
#print axioms SK.reach_roots
#check SK.touches_add_one
#print axioms SK.touches_add_one
#check SK.rooted_count
#print axioms SK.rooted_count
#check SK.forest_exponent
#print axioms SK.forest_exponent
