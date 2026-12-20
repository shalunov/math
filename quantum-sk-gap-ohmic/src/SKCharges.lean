module
public import SKRealize

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
variable {ps qs : List (Pair n)} {e : Pair n}

theorem reached_mono (h : T ⊆ S) (ps : List (Pair n)) :
    reached T ps ⊆ reached S ps := by
  induction ps with
  | nil => exact h
  | cons e ps ih =>
    rw [reached,reached];exact insert_subset_insert _ (insert_subset_insert _ ih)

theorem rooted_mono (h : T ⊆ S) (r : rooted T ps) : rooted S ps := by
  induction ps with
  | nil => rw [rooted];trivial
  | cons e ps ih =>
    rw [rooted] at r ⊢
    exact ⟨ih r.1,r.2.imp (fun m => reached_mono h ps m) (fun m => reached_mono h ps m)⟩

theorem in_old (h : T ⊆ S) (ps qs : List (Pair n)) :
    reached T ps ⊆ reached S (ps++qs) := (reached_mono h ps).trans (reach_append S ps qs).1

theorem support_size (h : rooted S ps) {j : ℕ} (hj : ps.length ≤ j) :
    (reached S ps).card ≤ S.card + j :=
  (rooted_count h).1.trans (Nat.add_le_add_left (ps.toFinset_card_le.trans hj) _)

theorem incident_count (S : Finset (Fin n)) : (incident S).card ≤ S.card * n := by
  let g : Pair n → Fin n × Fin n := fun a => if a.val.1 ∈ S then a.val else a.val.swap
  have v : (incident S).card ≤ (S ×ˢ (univ : Finset (Fin n))).card := by
    apply card_le_card_of_injOn g
    · intro a ha
      have q := (mem_filter.mp ha).2
      simp only [g,SetLike.mem_coe,mem_product,mem_univ,and_true]
      split
      · assumption
      · exact q.resolve_left (by assumption)
    · intro a _ b _ hab
      have x := a.property
      have y := b.property
      apply Subtype.ext
      unfold g at hab
      split at hab <;> split at hab
      · exact hab
      · have u := congrArg Prod.fst hab
        have v := congrArg Prod.snd hab
        simp only [Prod.fst_swap,Prod.snd_swap] at u v
        exact False.elim (by order)
      · have u := congrArg Prod.fst hab
        have v := congrArg Prod.snd hab
        simp only [Prod.fst_swap,Prod.snd_swap] at u v
        exact False.elim (by order)
      · exact Prod.swap_injective hab
  simpa using v

def eligible (b : Bool) (S : Finset (Fin n)) (ps : List (Pair n)) (e : Pair n) :=
  if b then e ∈ ps else e.val.1 ∈ reached S ps ∧ e.val.2 ∈ reached S ps

def oldCount (b : Bool) (q j : ℕ) := if b then j else (q+j)^2

theorem old_count (b : Bool) (U : Finset (Pair n)) (h : rooted S ps) {j : ℕ}
    (hj : ps.length ≤ j) :
    (U.filter (eligible b S ps)).card ≤ oldCount b S.card j := by
  cases b with
  | true =>
    apply le_trans _ (ps.toFinset_card_le.trans hj)
    exact card_le_card fun a ha => List.mem_toFinset.mpr ((mem_filter.mp ha).2)
  | false =>
    have q := support_size h hj
    have v : (U.filter (eligible false S ps)).card ≤ (reached S ps ×ˢ reached S ps).card :=
      card_le_card_of_injOn Subtype.val
        (fun a ha => mem_product.mpr (mem_filter.mp ha).2)
        (fun _ _ _ _ h => Subtype.ext h)
    rw [card_product] at v
    exact v.trans (by simp only [oldCount,Bool.false_eq_true,if_false,sq];exact Nat.mul_le_mul q q)

def charge (b : Bool) (S : Finset (Fin n)) (ps : List (Pair n)) : ℝ :=
  if b = true → growing S ps then (n:ℝ)⁻¹ ^ freshSites S ps else 0

theorem charge_nn (b : Bool) (S : Finset (Fin n)) (ps : List (Pair n)) : 0 ≤ charge b S ps := by
  unfold charge;split <;> positivity

theorem fresh_step (e : Pair n) (S : Finset (Fin n)) (ps : List (Pair n))
    (h : ¬ (e.val.1 ∈ reached S ps ∧ e.val.2 ∈ reached S ps)) :
    freshSites S ps + 1 ≤ freshSites S (e::ps) := by
  have v : reached S ps ⊂ reached S (e::ps) := by
    rw [reached]
    refine ⟨(subset_insert _ _).trans (subset_insert _ _),fun q => ?_⟩
    exact h ⟨q (mem_insert_self ..),q (mem_insert_of_mem (mem_insert_self ..))⟩
  have a := card_lt_card v
  have c := card_le_card (reach_roots S ps)
  unfold freshSites;omega

-- REPORTS
end SK
end
end
#check SK.reached_mono
#print axioms SK.reached_mono
#check SK.rooted_mono
#print axioms SK.rooted_mono
#check SK.in_old
#print axioms SK.in_old
#check SK.support_size
#print axioms SK.support_size
#check SK.incident_count
#print axioms SK.incident_count
#check SK.old_count
#print axioms SK.old_count
#check SK.charge_nn
#print axioms SK.charge_nn
#check SK.fresh_step
#print axioms SK.fresh_step
