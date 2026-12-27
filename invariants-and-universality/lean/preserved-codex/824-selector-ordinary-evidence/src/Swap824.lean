import ConeTransfer824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
open IU16410
namespace Brief824.Swap
open Indexed UnionCode Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def graph (i j : O M) :=
  liftEdge h (zero h) (one h) Eq i j ∨ liftEdge h (one h) (zero h) Eq i j ∨
  (i = j ∧ gate M i)
theorem graph_in : RelIn M (graph h) :=
  Indexed.union h (tagged h _ _ (diag h))
    (Indexed.union h (tagged h _ _ (diag h)) (gateIn h))

noncomputable def exchange (a : O M) := @ite _ (a = zero h) (Classical.propDecidable _) (one h)
  (@ite _ (a = one h) (Classical.propDecidable _) (zero h) a)

theorem graph_iff (a k j : O M) :
    graph h (pair h a k) j ↔ j = pair h (exchange h a) k := by
  obtain ⟨b,i,rfl⟩ := decompose h j
  have nz := (numbers h).1
  have z : M.mem (zero h).val M.two := h.zero_le (h.succ_nat h.zero_nat)
  have o : M.mem (one h).val M.two := (h.succ_iff ..).mpr (.inl rfl)
  simp only [graph,lift_iff,pair_eq,gate_ok,exchange]
  by_cases az : a = zero h
  · subst a
    grind
  by_cases ao : a = one h
  · subst a
    grind
  have g := notbit h az ao
  grind

theorem total (i : O M) : ∃ j, graph h i j := by
  obtain ⟨a,k,rfl⟩ := decompose h i
  exact ⟨_,(graph_iff h a k _).mpr rfl⟩

noncomputable def sw (i : O M) := Classical.choose (total h i)
theorem sw_pair (a k : O M) : sw h (pair h a k) = pair h (exchange h a) k :=
  (graph_iff h ..).mp (Classical.choose_spec (total h _))
theorem sw_iff (i j : O M) : graph h i j ↔ j = sw h i := by
  obtain ⟨a,k,rfl⟩ := decompose h i
  rw [sw_pair,graph_iff]
theorem twice (i : O M) : sw h (sw h i) = i := by
  obtain ⟨a,k,rfl⟩ := decompose h i
  have ne := (numbers h).1
  rw [sw_pair,sw_pair]
  have t : exchange h (exchange h a) = a := by unfold exchange; grind
  rw [t]

theorem pull (V : M.obj) : SetIn M (fun i => Holds M V (sw h i)) := by
  obtain ⟨G,g⟩ := graph_in h
  refine set_by h _ (someQ (both (cell 2 1 0) (both (.mem 0 3) (.mem 0 4))))
    (push G (push M.omega fun _ => V)) ?_
  intro x
  simp only [some_ok,both_ok,cell_ok _ h,mem_ok,push]
  constructor
  · rintro ⟨y,t,ny,yv⟩
    have e := (sw_iff h x ⟨y,ny⟩).mp ((g ..).mp t)
    rw [← e]
    exact yv
  · exact fun v => ⟨_,(g x (sw h x)).mpr ((sw_iff h ..).mpr rfl),(sw h x).property,v⟩

def transposed (p q : M.obj) :=
  ∀ i j : O M, edge M q i.val j.val ↔ edge M p (sw h i).val (sw h j).val

theorem transpose {p : M.obj} (cp : code M p) : ∃ q, code M q ∧ transposed h p q := by
  obtain ⟨E,w,r⟩ := readCode h cp
  let R := fun i j => Arc M E (sw h i) (sw h j)
  have rel : RelIn M R := by
    obtain ⟨G,g⟩ := compose_in h (graph_in h) (Indexed.flip h
      (compose_in h (graph_in h) (Indexed.flip h (raw E))))
    refine ⟨G,fun i j => (g i j).trans ?_⟩
    unfold compose R
    simp only [sw_iff,exists_eq_left]
  have wf : WF M R := by
    intro S s ne
    obtain ⟨A,sub,a⟩ := pull h S
    obtain ⟨i,si⟩ := h.inhabited_of_ne ne
    let v : O M := ⟨i,s i si⟩
    have va : Holds M A (sw h v) := (a _).mpr (by simp only [twice]; exact si)
    obtain ⟨k,ak,t⟩ := w A sub (h.ne_empty va)
    refine ⟨sw h k,(a _).mp ak,?_⟩
    intro j sj e
    unfold R at e
    rw [twice] at e
    exact t _ ((a (sw h j)).mpr (by simp only [twice];exact sj)) e
  obtain ⟨q,cq,e⟩ := record h rel wf
  exact ⟨q,cq,fun _ _ => (e ..).trans (r ..).symm⟩
end Brief824.Swap
