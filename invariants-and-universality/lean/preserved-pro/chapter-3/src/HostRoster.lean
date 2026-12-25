import HostApprox

namespace InvariantsUniversality.HomogeneousHost.Scott
open Set Function MeasureTheory
open scoped Classical

universe u v

private abbrev LayerKey {I : Type v} [Preorder I] (i : I) := Probe ⊕ (Iio i × Word)

variable {X : Type u} {I : Type v} [LinearOrder I] [WellFoundedLT I]

/-- For a fixed reference point record the atomic probes and, at each lower
rank, which reference tuples are matched by a one-point extension. -/
private def profile (M : X → Diagram) (i : I) (p x : X) (u : Word) : LayerKey i → Prop
  | .inl z => test (M x) u z
  | .inr (j,w) => ∃ a : ℕ, Approx j.val (M x) (a :: u) (M p) w

private theorem profile_iff {M : X → Diagram} {p x y : X} {i : I}
    (hx : ∀ j, j < i → leLayer M j x p)
    (hy : ∀ j, j < i → leLayer M j y p) (u v : Word) :
    (∀ k : LayerKey i, profile M i p x u k ↔ profile M i p y v k) ↔
      Approx i (M x) u (M y) v := by
  constructor
  · intro same
    rw [approx_eq]
    refine ⟨fun z => same (.inl z),?_⟩
    intro j
    constructor
    · intro a
      obtain ⟨w,aw⟩ := hx j.val (mem_Iio.mp j.property) (a :: u)
      obtain ⟨b,bw⟩ := (same (.inr (j,w))).mp ⟨a,aw⟩
      exact ⟨b,approx_trans aw (approx_symm bw)⟩
    · intro b
      obtain ⟨w,bw⟩ := hy j.val (mem_Iio.mp j.property) (b :: v)
      obtain ⟨a,aw⟩ := (same (.inr (j,w))).mpr ⟨b,bw⟩
      exact ⟨a,approx_trans aw (approx_symm bw)⟩
  · intro h
    rw [approx_eq] at h
    rintro (z | ⟨j,w⟩)
    · exact h.1 z
    · constructor
      · rintro ⟨a,aw⟩
        obtain ⟨b,ab⟩ := (h.2 j).1 a
        exact ⟨b,approx_trans (approx_symm ab) aw⟩
      · rintro ⟨b,bw⟩
        obtain ⟨a,ab⟩ := (h.2 j).2 b
        exact ⟨a,approx_trans ab bw⟩

variable [MeasurableSpace X] [Countable I]

private theorem profile_borel {M : X → Diagram} (m : Measurable M)
    (i : I) (p : X) (u : Word) (k : LayerKey i) :
    MeasurableSet {x | profile M i p x u k} := by
  rcases k with z | ⟨j,w⟩
  · exact test_borel m u z
  · change MeasurableSet {x | ∃ a : ℕ, Approx j.val (M x) (a :: u) (M p) w}
    exact exB fun a => approx_borel j.val m (measurable_const (a := M p)) (a :: u) w


/-- Relative to one reference structure, a countable list of binary words
reads the inclusion comparison on the entire common lower-layer class. -/
theorem layer_read {M : X → Diagram} (m : Measurable M) (i : I) (p : X) :
    ∃ G : X → ℕ → ℕ → Bool, Measurable G ∧ ∀ x y,
      (∀ j, j < i → leLayer M j p x ∧ leLayer M j x p) →
      (∀ j, j < i → leLayer M j p y ∧ leLayer M j y p) →
      (leLayer M i x y ↔ range (G x) ⊆ range (G y)) := by
  let _ : Nonempty (LayerKey i) := ⟨.inl (.inl 0)⟩
  obtain ⟨key,hkey⟩ := exists_surjective_nat (LayerKey i)
  obtain ⟨word,hword⟩ := exists_surjective_nat Word
  let bit (x : X) (u : Word) (n : ℕ) := decide (profile M i p x u (key n))
  let G (x : X) (r : ℕ) := bit x (word r)
  refine ⟨G,?_,?_⟩
  · refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun n => ?_
    have meas := profile_borel m i p (word r) (key n)
    refine measurable_to_countable' fun b => ?_
    change MeasurableSet {x | decide (profile M i p x (word r) (key n)) = b}
    cases b
    · simp only [decide_eq_false_iff_not]
      exact meas.compl
    · simp only [decide_eq_true_eq]
      exact meas
  · intro x y hx hy
    have read (u v : Word) : bit x u = bit y v ↔ Approx i (M x) u (M y) v := by
      refine Iff.trans ?_ (profile_iff (fun j hj => (hx j hj).2)
        (fun j hj => (hy j hj).2) u v)
      constructor
      · intro e k
        obtain ⟨n,rfl⟩ := hkey k
        have h := congrFun e n
        change decide (profile M i p x u (key n)) = decide (profile M i p y v (key n)) at h
        exact ⟨fun a => of_decide_eq_true (h.symm.trans (decide_eq_true a)),
          fun b => of_decide_eq_true (h.trans (decide_eq_true b))⟩
      · intro same
        funext n
        exact congrArg (fun q : Prop => decide q) (propext (same (key n)))
    constructor
    · rintro le _ ⟨r,rfl⟩
      obtain ⟨v,hv⟩ := le (word r)
      obtain ⟨s,rfl⟩ := hword v
      exact ⟨s,((read _ _).mpr hv).symm⟩
    · intro sub u
      obtain ⟨r,rfl⟩ := hword u
      obtain ⟨s,hs⟩ := sub (mem_range_self r)
      exact ⟨word s,(read _ _).mp hs.symm⟩

end InvariantsUniversality.HomogeneousHost.Scott

#print axioms InvariantsUniversality.HomogeneousHost.Scott.layer_read

