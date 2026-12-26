import IU233Analytic

/-! Pointwise selection on the exact projection, measurable for every
sigma-algebra containing the analytic subsets of the input. -/
open Set Filter MeasureTheory Function
open InvariantsUniversality.Chapter4.AnalyticBaire
open scoped Classical

namespace InvariantsUniversality.Resampling.Collision
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]

private theorem word_open (p : PrefixWord) : IsOpen (wordCylinder p) := by
  have h : wordCylinder p = ⋂ i : Fin p.1, {x : ℕ → ℕ | x i.val = p.2 i} := by
    ext x
    simp only [wordCylinder, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_discrete ({p.2 i} : Set ℕ)).preimage (show Continuous (fun z : ℕ → ℕ => z i.val) from continuous_apply _)

private theorem right_inverse_on_range
    (ma : ∀ s : Set X, AnalyticSet s → MeasurableSet s)
    (f : (ℕ → ℕ) → X) (hf : Continuous f) :
    ∃ b : X → ℕ → ℕ, Measurable b ∧ ∀ x ∈ range f, f (b x) = x := by
  let H (p : PrefixWord) := f '' wordCylinder p
  have mH (p : PrefixWord) : MeasurableSet (H p) :=
    ma _ ((word_open p).analyticSet_image hf)
  let test (p : PrefixWord) (x : X) (i : ℕ) := x ∉ H p ∨ x ∈ H (appendDigit p i)
  have step (p : PrefixWord) (x : X) : ∃ i, test p x i := by
    by_cases h : x ∈ H p
    · change x ∈ f '' wordCylinder p at h
      rw [wordCylinder_children, image_iUnion] at h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i, Or.inr hi⟩
    · exact ⟨0, Or.inl h⟩
  let digit (p : PrefixWord) (x : X) := Nat.find (step p x)
  have md (p : PrefixWord) : Measurable (digit p) :=
    measurable_find (step p) (fun i => (mH p).compl.union (mH (appendDigit p i)))
  let w : (n : ℕ) → X → Fin n → ℕ :=
    Nat.rec (motive := fun n => X → Fin n → ℕ) (fun _ => Fin.elim0)
      (fun n v x => Fin.snoc (v x) (digit ⟨n,v x⟩ x))
  have mw (n : ℕ) : Measurable (w n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have ms : Measurable (fun q : X × (Fin n → ℕ) =>
          Fin.snoc (α := fun _ => ℕ) q.2 (digit ⟨n,q.2⟩ q.1)) := by
        apply measurable_from_prod_countable_left
        intro v
        exact (measurable_of_countable (fun k => Fin.snoc (α := fun _ => ℕ) v k)).comp
          (md ⟨n,v⟩)
      exact ms.comp (measurable_id.prodMk ih)
  let b (x : X) (n : ℕ) := w (n+1) x (Fin.last n)
  refine ⟨b, measurable_pi_iff.mpr (fun n =>
    (measurable_pi_apply (Fin.last n)).comp (mw (n+1))), ?_⟩
  intro x hx
  have live (n : ℕ) : x ∈ H ⟨n,w n x⟩ := by
    induction n with
    | zero =>
      change x ∈ f '' wordCylinder firstWord
      rwa [wordCylinder_first,image_univ]
    | succ n ih => exact (Nat.find_spec (step ⟨n,w n x⟩ x)).resolve_left (not_not.mpr ih)
  have coh (n : ℕ) (i : Fin n) : w n x i = b x i.val := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      refine Fin.lastCases rfl (fun j => ?_) i
      change Fin.snoc (α := fun _ => ℕ) (w n x) (digit ⟨n,w n x⟩ x) j.castSucc = _
      rw [Fin.snoc_castSucc]
      exact ih j
  apply (continuous_prefix_closures_determine hf (b x) x ?_).symm
  intro n
  rw [← show w n x = fun i : Fin n => b x i.val from funext (coh n)]
  exact subset_closure (live n)

variable [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem select_on_projection
    (ma : ∀ s : Set X, AnalyticSet s → MeasurableSet s)
    {S : Set (X × Y)} (a : AnalyticSet S) (hn : S.Nonempty) :
    ∃ w : X → Y, Measurable w ∧
      (∀ x ∈ Prod.fst '' S, (x,w x) ∈ S) ∧
      (∀ x y, x ∉ Prod.fst '' S → y ∉ Prod.fst '' S → w x = w y) := by
  have mp := ma _ (a.image_of_continuous continuous_fst)
  rw [AnalyticSet] at a
  obtain ⟨g,hg,rfl⟩ := a.resolve_left hn.ne_empty
  obtain ⟨b,mb,hb⟩ := right_inverse_on_range ma (Prod.fst ∘ g) hg.fst
  let D := Prod.fst '' range g
  let w := D.piecewise (Prod.snd ∘ g ∘ b) (fun _ => (g (fun _ => 0)).2)
  refine ⟨w, (hg.snd.measurable.comp mb).piecewise mp measurable_const, ?_, ?_⟩
  · intro x hx
    have hr : x ∈ range (Prod.fst ∘ g) := by
      obtain ⟨z,⟨u,rfl⟩,h⟩ := hx
      exact ⟨u,h⟩
    have e : (g (b x)).1 = x := hb x hr
    refine ⟨b x, Prod.ext e ?_⟩
    change (g (b x)).2 = w x
    simp only [w, D, piecewise_eq_of_mem _ _ _ hx, comp_apply]
  · intro x y hx hy
    simp only [w, D, piecewise_eq_of_notMem _ _ _ hx, piecewise_eq_of_notMem _ _ _ hy]

end
end InvariantsUniversality.Resampling.Collision
