import IUBadForestShift

/-! Building a labelled homomorphism by assigning one natural number
to each non-root vertex of the tree. Words are read from left to right
and reduced using a stack. -/
namespace IUA11.Shift
open Set Game Filter
noncomputable section

def push (w : Word) (i : I) : Word :=
  if w.head? = some i then w.tail else i :: w

abbrev Reduced (w : Word) := w.IsChain (· ≠ ·)

theorem push_reduced {w : Word} (h : Reduced w) (i : I) : Reduced (push w i) := by
  unfold push
  split
  · exact h.tail
  next hn =>
    exact h.cons fun j hj he => hn (he.symm ▸ hj)

theorem push_twice {w : Word} (h : Reduced w) (i : I) : push (push w i) i = w := by
  unfold push
  by_cases he : w.head? = some i
  · obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp he
    have hn : v.head? ≠ some i := fun h' => (List.isChain_cons.mp h).1 i h' rfl
    simp [hn]
  simp [he]

def reduce (w : Word) := w.foldl push []
theorem reduce_snoc (w : Word) (i : I) : reduce (w ++ [i]) = push (reduce w) i := by
  simp [reduce]

theorem reduced (w : Word) : Reduced (reduce w) := by
  induction w using List.reverseRecOn with
  | nil => exact List.isChain_nil
  | append_singleton w i ih => rw [reduce_snoc]; exact push_reduced ih i

theorem reduce_cancel (a : Word) (i : I) (b : Word) :
    reduce (a ++ i :: i :: b) = reduce (a ++ b) := by
  simp only [reduce,List.foldl_append,List.foldl_cons]
  change b.foldl push (push (push (reduce a) i) i) = _
  rw [push_twice (reduced a)]
  rfl

def paint (x : X) (a : Word → ℕ) : Word → X :=
  List.rec (motive := fun _ => X) x (fun i w y => step y i (a (i :: w).reverse))

theorem paint_cons (x : X) (a : Word → ℕ) (i : I) (w : Word) :
    paint x a (i :: w) = step (paint x a w) i (a (i :: w).reverse) := rfl

theorem paint_rich {x : X} (hx : Rich x) (a : Word → ℕ) (w : Word) :
    Rich (paint x a w) := by
  induction w with
  | nil => exact hx
  | cons _ _ ih => exact step_rich ih _ _

theorem paint_edge {x : X} (hx : Rich x) (a : Word → ℕ) (w : Word) (i : I) :
    Along i (paint x a w) (paint x a (push w i)) := by
  unfold push
  split
  next he =>
    obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp he
    exact (step_edge (paint_rich hx a v) _ _).symm
  exact step_edge (paint_rich hx a w) _ _

def raw (x : X) (a : Word → ℕ) (w : Word) := paint x a (reduce w)

def build {x : X} (hx : Rich x) (a : Word → ℕ) : Vertex := by
  refine ⟨raw x a,?_,?_⟩
  · intro w i
    unfold raw
    rw [reduce_snoc]
    exact paint_edge hx a _ i
  · intro b i c
    unfold raw
    rw [reduce_cancel]

theorem build_root {x : X} (hx : Rich x) (a : Word → ℕ) : root (build hx a) = x := rfl

theorem res_exists {P : X → Prop} (h : ∀ᶠ z in residual X, P z) (y : X) (n : ℕ) :
    ∃ z ∈ PiNat.cylinder y n, P z :=
  (dense_of_mem_residual (s := {z | P z}) h).inter_open_nonempty _
    (PiNat.isOpen_cylinder (fun _ => Bool) y n) ⟨y,PiNat.self_mem_cylinder _ _⟩

theorem uncountable : Uncountable Vertex := by
  constructor
  intro hc
  have h : ∀ᶠ x in residual X, ∀ f : Vertex, x ≠ root f := by
    refine eventually_countable_forall.mpr fun f => residual_of_prefix ?_
    intro y n
    by_cases he : y n = root f n
    · refine ⟨toggle n y,PiNat.mem_cylinder_iff.mpr fun j hj => toggle_other hj.ne _,
        n+1,fun z hz e => toggle_apply n y ?_⟩
      exact (PiNat.mem_cylinder_iff.mp hz n (by omega)).symm.trans
        ((congrFun e n).trans he.symm)
    refine ⟨y,PiNat.self_mem_cylinder y n,n+1,fun z hz e => he ?_⟩
    exact (PiNat.mem_cylinder_iff.mp hz n (by omega)).symm.trans (congrFun e n)
  obtain ⟨x,_,hx,hne⟩ := res_exists (rich_res.and h) (seed 0) 0
  exact hne (build hx (fun _ => 0)) rfl

end
end IUA11.Shift
