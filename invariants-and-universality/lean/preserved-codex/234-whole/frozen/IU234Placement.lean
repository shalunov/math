import IU234FirstFree

/-! An explicit first-free map into a prescribed comeager set. -/
noncomputable section
open Set Filter Topology Function
namespace IU234.Placement
namespace Schedule
variable {U : ℕ → Set Tape} (s : Schedule U)

def stage (i : ℕ) : ℕ := Classical.choose (cell s.increase s.start i)

theorem stage_eq {i k : ℕ} (lo : s.m k ≤ i) (hi : i < s.m (k+1)) :
    s.stage i = k := by
  have h : s.m (s.stage i) ≤ i ∧ i < s.m (s.stage i + 1) :=
    Classical.choose_spec (cell s.increase s.start i)
  have a := s.increase.lt_iff_lt.mp (h.1.trans_lt hi)
  have b := s.increase.lt_iff_lt.mp (lo.trans_lt h.2)
  omega

def index (k i : ℕ) : Fin (2^(s.slot k)) :=
  ⟨(i - edge (s.slot k)) % 2^(s.slot k),Nat.mod_lt _ (by positivity)⟩

def render (k : ℕ) (x : Tape) (i : ℕ) :=
  if i < edge (s.slot k) then (s.f k).t i
  else stretch (s.ordered.id_le k) (blocks x k) (s.index k i)

def map (x : Tape) : Tape := fun i => s.render (s.stage i) x i

theorem continuous_map : Continuous s.map := by
  refine continuous_pi fun i => ?_
  by_cases b : i < edge (s.slot (s.stage i))
  · simp only [map, render, b, ite_true]
    exact continuous_const
  · simp only [map, render, b, ite_false]
    exact continuous_apply _

theorem filler_interval (x : Tape) {k i : ℕ} (lo : s.m k ≤ i)
    (hi : i < edge (s.slot k)) : s.map x i = (s.f k).t i := by
  have h : i < s.m (k+1) := by
    rw [s.next_edge]
    exact hi.trans (edge_strict (Nat.lt_succ_self _))
  unfold map
  rw [s.stage_eq lo h, render, ite_eq_left hi]

theorem inside (k : ℕ) (x : Tape) : s.map x ∈ U k := by
  refine (s.f k).forces.2 _ ?_
  exact fun _ lo hi => s.filler_interval x lo (hi.trans_le (s.free_first k).2.1)

theorem encode (k : ℕ) (x : Tape) :
    blocks (s.map x) (s.slot k) = stretch (s.ordered.id_le k) (blocks x k) := by
  funext i
  let n := edge (s.slot k) + i.val
  have b : edge (s.slot k) ≤ n := Nat.le_add_right _ _
  have hi : n < s.m (k+1) := by
    rw [s.next_edge,edge_succ]
    exact Nat.add_lt_add_left i.isLt _
  have eq : s.index k n = i := by
    apply Fin.ext
    simp only [index,n,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt i.isLt]
  change s.map x n = _
  unfold map
  rw [s.stage_eq ((s.before k).trans b) hi, render, ite_eq_right (not_lt.mpr b), eq]

theorem idle (j : ℕ) (hj : j ∉ range s.slot) (x y : Tape) :
    blocks (s.map x) j = blocks (s.map y) j := by
  obtain ⟨k,lo,hi⟩ := cell s.increase s.start (edge j)
  rw [s.next_edge] at hi
  have lt : j < s.slot k := by
    have h := edge_strict.lt_iff_lt.mp hi
    have neq : s.slot k ≠ j := fun e => hj ⟨k,e⟩
    omega
  funext i
  have l := lo.trans (Nat.le_add_right _ i.val)
  have r : edge j + i.val < edge (s.slot k) := by
    apply lt_of_lt_of_le _ (edge_strict.monotone (show j + 1 ≤ s.slot k from lt))
    rw [edge_succ]
    exact Nat.add_lt_add_left i.isLt _
  exact (s.filler_interval x l r).trans (s.filler_interval y l r).symm

def layout : Layout s.map := ⟨s.slot,s.ordered,s.encode,s.idle⟩

theorem copy {C : Set Tape} (h : (⋂ k, U k) ⊆ C) : Copy Ed C s.map :=
  ⟨s.continuous_map,s.layout.injective,s.layout.reduction,
    fun x => h (mem_iInter.mpr fun k => s.inside k x)⟩

end Schedule

/-- Keep the actual schedule together with the copy, for reuse of its
full-cylinder and exact disagreement certificates. -/
theorem first_free_copy (C : Set Tape) (hc : C ∈ residual Tape) :
    ∃ (U : ℕ → Set Tape) (s : Schedule U),
      (∀ k, IsOpen (U k) ∧ Dense (U k)) ∧ (⋂ k, U k) ⊆ C ∧ Copy Ed C s.map := by
  obtain ⟨G,sub,g,dg⟩ := mem_residual.mp hc
  obtain ⟨U,op,eq⟩ := g.eq_iInter_nat
  have du (k : ℕ) : Dense (U k) := dg.mono (eq.subset.trans (iInter_subset _ k))
  have good : (⋂ k, U k) ⊆ C := eq.symm.subset.trans sub
  exact ⟨U,schedule op du,fun k => ⟨op k,du k⟩,good,(schedule op du).copy good⟩

theorem embedding (C : Set Tape) (hc : C ∈ residual Tape) : ∃ h, Copy Ed C h := by
  obtain ⟨_,s,_,_,e⟩ := first_free_copy C hc
  exact ⟨s.map,e⟩

end IU234.Placement
