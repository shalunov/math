import IU1853Amalgamation

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- Depth of the first n levels of S in the coordinates of T. -/
def AtDepth (n d : ℕ) (S T : Tree) : Prop :=
  Subtree S T ∧ ∃ R : Tree, S = compose T R ∧ depth R n = d

theorem node_before_depth (R : Tree) {n : ℕ} {x : BinNode} (hx : x.length < n) :
    (R.val x).length < depth R n := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hx).elim
  | succ n =>
    rw [height_eq,depth]
    exact Nat.lt_succ_of_le ((height_strict R).monotone (Nat.le_of_lt_succ hx))

theorem Agree.depth_eq {n : ℕ} {R Q : Tree} (ha : Agree n R Q) :
    depth R n = depth Q n := by
  cases n with
  | zero => rfl
  | succ n =>
    have he := ha (List.replicate n false) (by rw [List.length_replicate]; exact Nat.lt_succ_self _)
    rw [depth,depth,height,height,he]

theorem approx_at_depth {n d : ℕ} {S T : Tree} (h : AtDepth n d S T) :
    n ≤ d ∧ approx n S ⊆ approx d T := by
  obtain ⟨_,R,rfl,rfl⟩ := h
  constructor
  · cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.succ_le_succ (height_ge R n)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨R.val x,node_before_depth R hx,rfl⟩

/-- This is the least depth containing the finite approximation.
For positive n it is forced by any node of the last selected level. -/
theorem approx_at_depth_min {n d : ℕ} {S T : Tree} (h : AtDepth n d S T)
    {k : ℕ} (hk : approx n S ⊆ approx k T) : d ≤ k := by
  obtain ⟨_,R,rfl,rfl⟩ := h
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    let x := List.replicate n false
    have hx : x.length < n+1 := by simp [x]
    obtain ⟨y,hy,he⟩ := hk (mem_image_of_mem (compose T R).val hx)
    have ey : y = R.val x := T.property.1 he
    subst y
    exact hy

/-- A.3(a). Apply the same coordinate embedding to the refined tree.
This preserves the whole approximation at its original depth. -/
theorem agree_at_depth {n d : ℕ} {S T W : Tree} (h : AtDepth n d S T)
    (hw : Refines d W T) : ∃ V : Tree, AtDepth n d V W ∧ Agree n V S := by
  obtain ⟨_,R,rfl,rfl⟩ := h
  exact ⟨compose W R,⟨compose_subtree W R,R,rfl,rfl⟩,
    fun x hx => hw.2 (R.val x) (node_before_depth R hx)⟩

theorem depth_backward {n d : ℕ} {S T W : Tree} (h : AtDepth n d S W)
    (hw : Refines d W T) : AtDepth n d S T := by
  obtain ⟨hs,R,rfl,rfl⟩ := h
  obtain ⟨Q,hq,hfix⟩ := factor_refinement hw
  refine ⟨hs.trans hw.1,compose Q R,?_,?_⟩
  · rw [hq]
    rfl
  · exact Agree.depth_eq (show Agree n (compose Q R) R from
      fun x hx => hfix (R.val x) (node_before_depth R hx))

theorem depth_congr {n d : ℕ} {S T W : Tree} (h : AtDepth n d S T)
    (hw : Subtree W T) (ha : Agree n W S) : AtDepth n d W T := by
  obtain ⟨_,R,rfl,rfl⟩ := h
  obtain ⟨Q,hq⟩ := factor_subtree hw
  refine ⟨hw,Q,hq,?_⟩
  rw [hq] at ha
  exact Agree.depth_eq (show Agree n Q R from fun x hx => T.property.1 (ha x hx))

#print axioms approx_at_depth
#print axioms approx_at_depth_min
#print axioms agree_at_depth
#print axioms depth_backward
#print axioms depth_congr

end InvariantsUniversality.Return.CountableSeparation.Milliken
