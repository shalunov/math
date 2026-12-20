module
public import SKWickStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
/-- A leaf of the leftmost-position recursion, retaining unmatched labels
in discovery order and counting paired positions once per pair. -/
inductive MatchLeaf : List (Pair n) → List (Pair n) → ℕ → Prop
  | nil : MatchLeaf [] [] 0
  | single {ps ss r} (e : Pair n) : MatchLeaf ps ss r → MatchLeaf (e::ps) (e::ss) r
  | join {ps ss r} (i : Fin (List.length ps)) :
      MatchLeaf (ps.eraseIdx i) ss r → MatchLeaf (ps[i]::ps) ss (r+1)

/-- Each possible mate has its own index, even when its label occurs many times. -/
noncomputable def pairingSum (ps : List (Pair n)) (f : List (Pair n) → ℂ) : ℂ :=
  match ps with
  | [] => f []
  | e::qs => (∑ i : Fin qs.length, if qs[i] = e then pairingSum (qs.eraseIdx i) f else 0)
      + pairingSum qs (fun ss => f (e::ss))
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_cons];try omega
  all_goals exact Nat.lt_succ_of_le (List.length_eraseIdx_le ..)

theorem wick_aux {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) {A : Mat (Cube n)}
    (ha : stringUnit A) (ps es : List (Pair n)) :
    corr Γ β A ps es =
      pairingSum ps (fun ss => ∫ J, mixed (es++ss) (skTrace Γ β A) J ∂bondLaw n) := by
  match ps with
  | [] => rw [pairingSum,corr,List.append_nil];simp only [monom,one_mul]
  | e::qs =>
    rw [wick_step hg hb ha,pairingSum]
    congr 1
    · apply sum_congr rfl
      intro i _
      split
      · exact wick_aux hg hb ha (qs.eraseIdx i) es
      · rfl
    · rw [wick_aux hg hb ha qs (es++[e])]
      simp only [List.append_assoc,List.singleton_append]
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_cons];try omega
  all_goals exact Nat.lt_succ_of_le (List.length_eraseIdx_le ..)

theorem gaussian_pairings {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) {A : Mat (Cube n)}
    (ha : stringUnit A) (ps : List (Pair n)) :
    (∫ J, monom J ps * skTrace Γ β A J ∂bondLaw n) =
    pairingSum ps (fun ss => ∫ J, mixed ss (skTrace Γ β A) J ∂bondLaw n) :=
  wick_aux hg hb ha ps []

theorem leaf_counts {ps ss : List (Pair n)} {r : ℕ} (h : MatchLeaf ps ss r) :
    ps.length = ss.length + 2*r ∧ ps.toFinset.card ≤ ss.length + r := by
  induction h with
  | nil => simp
  | @single ps ss r e _ ih =>
    simp only [List.length_cons,List.toFinset_cons]
    have := Finset.card_insert_le e ps.toFinset
    omega
  | @join ps ss r i _ ih =>
    have q := List.length_eraseIdx_of_lt i.isLt
    have eq : ps.toFinset = insert ps[i] (ps.eraseIdx i).toFinset := by
      rw [← List.toFinset_cons]
      ext a
      rw [List.mem_toFinset,List.mem_toFinset]
      exact (List.getElem_cons_eraseIdx_perm i.isLt).symm.mem_iff
    have v := Finset.card_insert_le ps[i] (ps.eraseIdx i).toFinset
    simp only [List.length_cons,List.toFinset_cons,Finset.insert_eq_of_mem
      (show ps[i] ∈ ps.toFinset by simp)]
    rw [eq]
    have hi := i.isLt
    omega

-- REPORTS
end SK
end
end
#check SK.wick_aux
#print axioms SK.wick_aux
#check SK.gaussian_pairings
#print axioms SK.gaussian_pairings
#check SK.leaf_counts
#print axioms SK.leaf_counts
