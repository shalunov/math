import Mathlib.Topology.MetricSpace.PiNat

/-! The open-graph step of Galvin's theorem for the two-color arrows in §3.5.4. -/

namespace InvariantsUniversality.HomogeneousHost

open Set Function PiNat

private abbrev Bits354 := ℕ → Bool
private abbrev Stem354 := Bits354 × ℕ
private def cone354 (p : Stem354) : Set Bits354 := cylinder p.1 p.2

private theorem refine_cone354 (p : Stem354) (V : Set Bits354) (ho : IsOpen V)
    {a : Bits354} (ha : a ∈ cone354 p) (hav : a ∈ V) :
    ∃ q : Stem354, p.2 < q.2 ∧ cone354 q ⊆ cone354 p ∧ cone354 q ⊆ V := by
  have op : IsOpen (cone354 p) := isOpen_cylinder (fun _ => Bool) p.1 p.2
  obtain ⟨_, ⟨x,n,rfl⟩, _, sub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
      (show a ∈ cone354 p ∩ V from ⟨ha,hav⟩) (op.inter ho)
  let k := max (p.2 + 1) n
  have h : cone354 (x,k) ⊆ cone354 p ∩ V :=
    (cylinder_anti x (le_max_right (p.2 + 1) n)).trans sub
  exact ⟨(x,k), Nat.lt_of_succ_le (le_max_left (p.2+1) n), h.trans inter_subset_left, h.trans inter_subset_right⟩

private theorem split_cone354 (U : Set (Bits354 × Bits354)) (o : IsOpen U)
    (s : ∀ x y, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∈ U))
    (p : Stem354) (edge : ∃ x ∈ cone354 p, ∃ y ∈ cone354 p, x ≠ y ∧ (x,y) ∈ U) :
    ∃ child : Bool → Stem354,
      (∀ i, p.2 < (child i).2 ∧ cone354 (child i) ⊆ cone354 p) ∧
      ∀ i j, i ≠ j → ∀ x ∈ cone354 (child i), ∀ y ∈ cone354 (child j),
        x ≠ y ∧ (x,y) ∈ U := by
  obtain ⟨a,ha,b,hb,ne,ab⟩ := edge
  obtain ⟨V,W,ov,ow,av,bw,rectangle⟩ :=
    isOpen_prod_iff.mp (o.inter isClosed_diagonal.isOpen_compl) a b ⟨ab,ne⟩
  obtain ⟨l,hl,sl,lv⟩ := refine_cone354 p V ov ha av
  obtain ⟨r,hr,sr,rw'⟩ := refine_cone354 p W ow hb bw
  have cross (x : Bits354) (hx : x ∈ cone354 l) (y : Bits354) (hy : y ∈ cone354 r) :
      x ≠ y ∧ (x,y) ∈ U := by
    have h := rectangle (show (x,y) ∈ V ×ˢ W from ⟨lv hx, rw' hy⟩)
    exact ⟨h.2,h.1⟩
  refine ⟨fun i => if i then r else l, ?_, ?_⟩
  · rintro (_|_)
    · exact ⟨hl,sl⟩
    · exact ⟨hr,sr⟩
  · rintro (_|_) (_|_) h x hx y hy
    · exact (h rfl).elim
    · exact cross x hx y hy
    · obtain ⟨n,e⟩ := cross y hy x hx
      exact ⟨n.symm,(s y x n).mp e⟩
    · exact (h rfl).elim

/-- In every cylinder there is an edge, so keep the two children inside
a rectangle of distinct adjacent pairs. Along a branch the first n bits
are fixed by stage n. -/
private theorem all_cones354 (U : Set (Bits354 × Bits354)) (o : IsOpen U)
    (s : ∀ x y, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∈ U))
    (edge : ∀ p : Stem354, ∃ x ∈ cone354 p, ∃ y ∈ cone354 p, x ≠ y ∧ (x,y) ∈ U) :
    ∃ f : Bits354 → Bits354, Continuous f ∧
      ∀ x y, x ≠ y → f x ≠ f y ∧ (f x,f y) ∈ U := by
  obtain ⟨child, spec⟩ := Classical.axiomOfChoice fun p => split_cone354 U o s p (edge p)
  let path (x : Bits354) (n : ℕ) : Stem354 :=
    Nat.rec (motive := fun _ => Stem354) ((fun _ => false),0)
      (fun k p => child p (x k)) n
  have succ (x : Bits354) (n : ℕ) : path x (n+1) = child (path x n) (x n) := rfl
  have depth (x : Bits354) (n : ℕ) : n ≤ (path x n).2 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact ih.trans_lt ((spec (path x n)).1 (x n)).1
  have nested (x : Bits354) : Antitone (fun n => cone354 (path x n)) :=
    antitone_nat_of_succ_le fun n => ((spec (path x n)).1 (x n)).2
  have prefixEq (x y : Bits354) (n : ℕ) (h : x ∈ cylinder y n) : path x n = path y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [succ, succ, ih (cylinder_anti y (Nat.le_succ _) h), h n (Nat.lt_succ_self _)]
  let f (x : Bits354) (i : ℕ) := (path x (i+1)).1 i
  have mem (x : Bits354) (n : ℕ) : f x ∈ cone354 (path x n) := by
    intro i hi
    rcases le_total n (i+1) with h | h
    · exact nested x h (self_mem_cylinder _ _) i hi
    · exact (nested x h (self_mem_cylinder _ _) i (depth x (i+1))).symm
  refine ⟨f, continuous_pi fun i => continuous_iff_continuousAt.mpr fun x => ?_, ?_⟩
  · apply tendsto_nhds_of_eventually_eq
    apply Filter.Eventually.mono
      ((isOpen_cylinder (fun _ => Bool) x (i+1)).eventually_mem (self_mem_cylinder _ _))
    intro y hy
    exact congrArg (fun p : Stem354 => p.1 i) (prefixEq y x (i+1) hy)
  · intro x y h
    let n := firstDiff x y
    have e : path x n = path y n := prefixEq x y n (mem_cylinder_firstDiff x y)
    have hy := mem y (n+1)
    rw [succ, ← e] at hy
    exact (spec (path x n)).2 (x n) (y n) (apply_firstDiff_ne h) (f x) (mem x (n+1)) (f y) hy

/-- Galvin's open case. A cylinder with no edge contains an independent
copy of Cantor space, obtained by prefixing its defining word. -/
theorem open_pair_galvin (U : Set ((ℕ → Bool) × (ℕ → Bool))) (o : IsOpen U)
    (s : ∀ x y, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∈ U)) :
    ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ Function.Injective f ∧
      ∃ t : Prop, ∀ x y, x ≠ y → ((f x,f y) ∈ U ↔ t) := by
  by_cases h : ∀ p : Stem354, ∃ x ∈ cone354 p, ∃ y ∈ cone354 p, x ≠ y ∧ (x,y) ∈ U
  · obtain ⟨f, cf, hf⟩ := all_cones354 U o s h
    exact ⟨f, cf, fun x y e => Classical.byContradiction fun ne => (hf x y ne).1 e,
      True, fun x y ne => iff_true_intro (hf x y ne).2⟩
  · obtain ⟨p,hp⟩ := not_forall.mp h
    let f (x : Bits354) (i : ℕ) := if i < p.2 then p.1 i else x (i - p.2)
    have mem (x : Bits354) : f x ∈ cone354 p := fun _ hi => ite_eq_left hi
    have cf : Continuous f := by
      refine continuous_pi fun i => ?_
      by_cases hi : i < p.2
      · simp only [f, ite_eq_left hi]
        exact continuous_const
      · simp only [f, ite_eq_right hi]
        exact continuous_apply _
    have inj : Injective f := by
      intro x y e
      funext i
      have hh := congrFun e (i + p.2)
      simpa only [f, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left p.2 i)), Nat.add_sub_cancel] using hh
    refine ⟨f,cf,inj,False,fun x y ne => iff_false_intro fun hxy => ?_⟩
    exact hp ⟨f x,mem x,f y,mem y,inj.ne ne,hxy⟩

#print axioms open_pair_galvin

end InvariantsUniversality.HomogeneousHost
