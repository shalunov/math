import NamedHosts1634

/-! The code convention used to exclude a Borel decoder includes every
ordinary Borel subset of the Cantor square at the two-valued algebra.
We use a disjoint union of countable node sets and a fresh root. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Finish
open IU1634.Borel InvariantsUniversality.KunenBorel
open scoped Classical

abbrev Stream := RealName Prop

def cantor (x : Stream) : Cantor := fun n => if x n then true else false
def bitsOf (x : Cantor) : Stream := fun n => x n = true

theorem cantor_bits (x : Cantor) : cantor (bitsOf x) = x := by
  funext n
  simp only [cantor,bitsOf]
  by_cases h : x n = true
  · exact (ite_eq_left h).trans h.symm
  · exact (ite_eq_right h).trans (Bool.eq_false_iff.mpr h).symm

theorem bits_cantor (x : Stream) : bitsOf (cantor x) = x := by
  funext n
  simp [cantor,bitsOf]

theorem same_iff (a b : Prop) : same a b ↔ (a ↔ b) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

def coded (T : Test Prop) : Prop :=
  ∃ (c : Code Prop) (v : Values Prop),
    (∀ s : ℕ → Prop, (∀ i, (∀ j, c.edge i j → s j) → s i) → ∀ i, s i) ∧
    (∀ x y, v x y 0 ↔ T x y) ∧
    ∀ x y i, v x y i ↔ c.step x y (v x y) i

theorem code_test {T : Test Prop} (h : coded T) : bitTest T := by
  obtain ⟨c,v,hw,hr,hs⟩ := h
  simp only [bitTest,iSup_Prop_eq]
  refine ⟨c,v,?_⟩
  simp only [Code.reads,Code.wf,iInf_Prop_eq,inf_Prop_eq,same_iff]
  exact ⟨hw,fun x y => ⟨hr x y,hs x y⟩⟩

theorem leaves (l r : ℕ → Prop) :
    coded (fun x y => (∃ n, l n ∧ x n) ∨ (∃ n, r n ∧ y n)) := by
  let c : Code Prop := ⟨fun _ => l, fun _ => r, fun _ _ => False, fun _ _ => False⟩
  let v : Values Prop := fun x y _ => (∃ n, l n ∧ x n) ∨ (∃ n, r n ∧ y n)
  refine ⟨c,v,fun _ h i => h i (fun _ he => ?_),fun _ _ => Iff.rfl,fun x y i => ?_⟩
  · exact False.elim (he.elim id id)
  · simp [c,v,Code.step,iSup_Prop_eq]

def child (n i : ℕ) : ℕ := Nat.pair n i + 1

theorem nodes (S : ℕ → Prop) (hz : S 0) (hs : ∀ n i, S (child n i)) : ∀ k, S k := by
  rintro (_|k)
  · exact hz
  · simpa only [child,Nat.pair_unpair] using hs (Nat.unpair k).1 (Nat.unpair k).2

def graft {X : Type} (root : X) (d : ℕ → ℕ → X) : ℕ → X
  | 0 => root
  | k+1 => d (Nat.unpair k).1 (Nat.unpair k).2

@[simp] theorem graft_child {X : Type} (r : X) (d : ℕ → ℕ → X) (n i : ℕ) :
    graft r d (child n i) = d n i := by simp [child,graft]

def branch (neg : Prop) (c : ℕ → Code Prop) : Code Prop where
  left := graft (fun _ => False) fun n => (c n).left
  right := graft (fun _ => False) fun n => (c n).right
  pos := graft (fun k => ∃ n, k = child n 0 ∧ ¬ neg) fun n i k =>
    ∃ j, k = child n j ∧ (c n).pos i j
  neg := graft (fun k => ∃ n, k = child n 0 ∧ neg) fun n i k =>
    ∃ j, k = child n j ∧ (c n).neg i j

theorem branch_wf {c : ℕ → Code Prop} (neg : Prop)
    (hw : ∀ n (s : ℕ → Prop), (∀ i, (∀ j, (c n).edge i j → s j) → s i) → ∀ i, s i)
    (s : ℕ → Prop) (h : ∀ i, (∀ j, (branch neg c).edge i j → s j) → s i) :
    ∀ i, s i := by
  have sub (n : ℕ) : ∀ i, s (child n i) := by
    apply hw n (fun i => s (child n i))
    intro i hi
    apply h
    intro k hk
    simp only [branch,Code.edge,graft_child,sup_Prop_eq] at hk
    rcases hk with ⟨j,rfl,hj⟩|⟨j,rfl,hj⟩
    · exact hi j (Or.inl hj)
    · exact hi j (Or.inr hj)
  refine nodes s (h 0 ?_) sub
  intro k hk
  change (∃ n, k = child n 0 ∧ ¬ neg) ∨ (∃ n, k = child n 0 ∧ neg) at hk
  rcases hk with ⟨n,rfl,_⟩|⟨n,rfl,_⟩ <;> exact sub n 0

theorem child_step (neg : Prop) (c : ℕ → Code Prop) (u : Stream)
    (x y : Stream) (n i : ℕ) :
    (branch neg c).step x y u (child n i) ↔ (c n).step x y (fun j => u (child n j)) i := by
  simp only [Code.step,branch,graft_child,sup_Prop_eq,iSup_Prop_eq,inf_Prop_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k,⟨⟨j,rfl,hj⟩,hv⟩|⟨⟨j,rfl,hj⟩,hv⟩⟩
    · exact ⟨j,Or.inl ⟨hj,hv⟩⟩
    · exact ⟨j,Or.inr ⟨hj,hv⟩⟩
  · rintro ⟨j,⟨hj,hv⟩|⟨hj,hv⟩⟩
    · exact ⟨_,Or.inl ⟨⟨j,rfl,hj⟩,hv⟩⟩
    · exact ⟨_,Or.inr ⟨⟨j,rfl,hj⟩,hv⟩⟩

theorem root_step (neg : Prop) (c : ℕ → Code Prop) (u : Stream) (x y : Stream) :
    (branch neg c).step x y u 0 ↔ ∃ n, (¬ neg ∧ u (child n 0)) ∨ (neg ∧ ¬ u (child n 0)) := by
  simp only [Code.step,branch,graft,sup_Prop_eq,iSup_Prop_eq,inf_Prop_eq,false_and,
    exists_const,false_or]
  constructor
  · rintro ⟨k,⟨⟨n,rfl,hn⟩,hv⟩|⟨⟨n,rfl,hn⟩,hv⟩⟩
    · exact ⟨n,Or.inl ⟨hn,hv⟩⟩
    · exact ⟨n,Or.inr ⟨hn,hv⟩⟩
  · rintro ⟨n,⟨hn,hv⟩|⟨hn,hv⟩⟩
    · exact ⟨_,Or.inl ⟨⟨n,rfl,hn⟩,hv⟩⟩
    · exact ⟨_,Or.inr ⟨⟨n,rfl,hn⟩,hv⟩⟩

theorem combine (neg : Prop) {T : ℕ → Test Prop} (ht : ∀ n, coded (T n)) :
    coded (fun x y => ∃ n, (¬ neg ∧ T n x y) ∨ (neg ∧ ¬ T n x y)) := by
  choose c v h using ht
  let val (x y : Stream) := graft
    (∃ n, (¬ neg ∧ T n x y) ∨ (neg ∧ ¬ T n x y)) (fun n => v n x y)
  refine ⟨branch neg c,val,branch_wf neg (fun n => (h n).1),
    fun _ _ => Iff.rfl,fun x y => nodes _ ?_ ?_⟩
  · rw [root_step]
    simp only [val,graft_child,fun n => (h n).2.1 x y]
    exact Iff.rfl
  · intro n i
    rw [child_step]
    simp only [val,graft_child]
    exact (h n).2.2 x y i

/-- The σ-algebra generated by the two input streams is contained in
the graph codes. This argument uses ordinary Mathlib measurability. -/
abbrev tests : MeasurableSpace (Stream × Stream) where
  MeasurableSet' s := coded fun x y => (x,y) ∈ s
  measurableSet_empty := by
    simpa using leaves (fun _ => False) (fun _ => False)
  measurableSet_compl := by
    intro s hs
    simpa using combine True (T := fun _ x y => (x,y) ∈ s) (fun _ => hs)
  measurableSet_iUnion := by
    intro s hs
    simpa using combine False (T := fun n x y => (x,y) ∈ s n) hs

theorem cantor_measurable :
    @Measurable (Stream × Stream) (Cantor × Cantor) tests _
      (fun z => (cantor z.1,cantor z.2)) := by
  let _ : MeasurableSpace (Stream × Stream) := tests
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro n
    apply Measurable.ite _ measurable_const measurable_const
    change coded (fun x _ => x n)
    simpa using leaves (fun m => n = m) (fun _ => False)
  · apply measurable_pi_iff.mpr
    intro n
    apply Measurable.ite _ measurable_const measurable_const
    change coded (fun _ y => y n)
    simpa using leaves (fun _ => False) (fun m => n = m)

theorem ordinary_borel {s : Set (Cantor × Cantor)} (hs : MeasurableSet s) :
    bitTest (fun x y : Stream => (cantor x,cantor y) ∈ s) :=
  code_test (cantor_measurable hs)

end IU1634.Finish
