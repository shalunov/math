import IU324Prescribed
import IU324Copy

/-!
§3.2.4 on the original ordinary carrier. The fixed witness on any
prescribed copy dominates every permitted fiber after a common thinning.
The remaining numerical statement concerns finite families alone.
-/

open Set Function CE
namespace IU324
noncomputable section
universe v
variable {a : Large → Large} {n b : ℕ}

theorem identity_copy : Subcopy id := ⟨injective_id,id,measurable_id,fun _ _ h => h⟩

/-- One thinning works for all arities, every countable family Z, and all
generator choices. For finite Z the fiber is a literal bijective copy of
the generators. No initial preservation hypothesis is imposed on a. -/
theorem prescribed_witness (ha : Subcopy a) :
    ∃ d, IsCopy d ∧ Meets d ∧ Meets (a ∘ d) ∧ Binary (a ∘ d) ∧
      ∀ (n : ℕ) (Z : Set (Set C)), (∀ x ∈ Z, x.Countable) →
      Nonempty (Generators n Z ≃
        ↥(Fiber (witness (n := n)) (range a) (reads (a ∘ d) '' Z))) := by
  obtain ⟨d,hd,hm,ho,hb⟩ := thin_subcopy Copy.unary ha
  exact ⟨d,hd,hm,ho,hb,fun _ _ hz => all_generators ha.1 hd.1 ho hz⟩

/-- Every occupied Venn cell, including the empty column, remains infinite
in both images, with the very same d used for every j and n. -/
theorem prescribed_venn (ha : Subcopy a) :
    ∃ d, IsCopy d ∧ Meets d ∧ Meets (a ∘ d) ∧
      ∀ j : ℕ, ∃ s : Fin j → Set C, (∀ i, (s i).Countable) ∧
        AllCells s ∧ AllCells (reads d ∘ s) ∧ AllCells (reads (a ∘ d) ∘ s) ∧
        ∀ n : ℕ, Nonempty (Generators n (cl (range s)) ≃
          ↥(Fiber (witness (n := n)) (range a) (cl (range (reads (a ∘ d) ∘ s))))) := by
  obtain ⟨d,hd,hm,ho,hb,key⟩ := prescribed_witness ha
  refine ⟨d,hd,hm,ho,fun j => ?_⟩
  obtain ⟨s,hc,hs⟩ := venn j
  refine ⟨s,hc,hs,map_cells hd.1 (binary_local hd.2.1) hc hs,
    map_cells (ha.1.comp hd.1) hb hc hs,fun n => ?_⟩
  have h : ∀ x ∈ range s, x.Countable := by rintro _ ⟨i,rfl⟩; exact hc i
  rw [range_comp,map_cl ho (finite_range s) h]
  exact key n _ (small_cl h)

/-- The local copy is chosen before any comparison copy is prescribed.
For each color of each function one finite Z then works against all of
those comparison copies. -/
theorem simultaneous_comparison (ha : Subcopy a)
    {I : Type} [Countable I] {k : I → ℕ} {Out : I → Type v}
    {f : ∀ i, NSet Large (k i) → Out i} (hf : ∀ i, Regular (f i))
    (hc : ∀ i, CountableFibers (f i)) :
    ∃ c, Subcopy c ∧ range c ⊆ range a ∧ ∀ i y,
      ∃ Z : Set (Set C), Z.Finite ∧ (∀ x ∈ Z, x.Countable) ∧
      Nonempty (↥(Fiber (f i) (range c) y) ↪ Generators (k i) Z) ∧
      ∀ p, Subcopy p → ∃ W,
        Nonempty (Generators (k i) Z ≃ ↥(Fiber (witness (n := k i)) (range p) W)) ∧
        Nonempty (↥(Fiber (f i) (range c) y) ↪ ↥(Fiber (witness (n := k i)) (range p) W)) := by
  obtain ⟨c,hc',hs,h⟩ := simultaneous_parameters (f := f) Copy.colors ha hf hc
  refine ⟨c,hc',hs,fun i y => ?_⟩
  obtain ⟨Z,hz,hh,⟨j⟩⟩ := h i y
  refine ⟨Z,hz,hh,⟨j⟩,fun p hp => ?_⟩
  obtain ⟨d,_,_,_,_,key⟩ := prescribed_witness hp
  obtain ⟨q⟩ := key (k i) Z hh
  exact ⟨_,⟨q⟩,⟨j.trans q.toEmbedding⟩⟩

def GeneratorBound (n b : ℕ) : Prop :=
  ∀ Z : Set (Set C), Z.Finite → (∀ x ∈ Z, x.Countable) → Nonempty (Generators n Z ↪ Fin b)

/-- The fixed coloring on any admissible copy has exactly the same
possible uniform bounds as the finite generator calculation. -/
theorem witness_iff_generators (ha : Subcopy a) :
    Bounded (witness (n := n)) (range a) b ↔ GeneratorBound n b := by
  constructor
  · intro h Z _ hc
    obtain ⟨d,_,_,_,_,key⟩ := prescribed_witness ha
    obtain ⟨e⟩ := key n Z hc
    obtain ⟨g⟩ := h (reads (a ∘ d) '' Z)
    exact ⟨e.toEmbedding.trans g⟩
  · intro h Z
    let F := Fiber (witness (n := n)) (range a) Z
    by_cases ne : F.Nonempty
    · obtain ⟨u,_,rfl⟩ := ne
      have hc : ∀ x ∈ Subtype.val '' u.val, x.Countable := by
        rintro _ ⟨v,_,rfl⟩
        exact v.property.1
      obtain ⟨j⟩ := h (witness u) (finite_cl (u.property.finite.image _)) (small_cl hc)
      let g : ↥(Fiber witness (range a) (witness u)) → Generators n (witness u) :=
        fun v => ⟨Subtype.val '' v.val.val,v.val.property.image _ Subtype.val_injective.injOn,
          v.property.2⟩
      have gi : Injective g := fun _ _ eq => Subtype.ext (Subtype.ext
        (image_injective.mpr Subtype.val_injective
          (congrArg (fun S : Generators n (witness u) => S.val) eq)))
      exact ⟨(Embedding.mk g gi).trans j⟩
    · exact ⟨⟨fun u => (ne ⟨u.val,u.property⟩).elim,fun u => (ne ⟨u.val,u.property⟩).elim⟩⟩

theorem simultaneous_generator_bound (ha : Subcopy a)
    {I : Type} [Countable I] {k : I → ℕ} {Out : I → Type v}
    {f : ∀ i, NSet Large (k i) → Out i} (hf : ∀ i, Regular (f i))
    (hc : ∀ i, CountableFibers (f i)) :
    ∃ c, Subcopy c ∧ range c ⊆ range a ∧ ∀ i b,
      GeneratorBound (k i) b → Bounded (f i) (range c) b := by
  obtain ⟨c,hs,hsub,h⟩ := simultaneous_parameters (f := f) Copy.colors ha hf hc
  refine ⟨c,hs,hsub,fun i b hb y => ?_⟩
  obtain ⟨Z,hz,hcZ,⟨j⟩⟩ := h i y
  obtain ⟨e⟩ := hb Z hz hcZ
  exact ⟨j.trans e⟩

theorem achievable_iff_generators :
    Achievable.{v} n b ↔ GeneratorBound n b := by
  constructor
  · intro h
    let g : Set (Set C) → ULift.{v} (Set (Set C)) := ULift.up
    obtain ⟨hr,hc⟩ := lift_output witness g (fun _ _ e => congrArg ULift.down e)
      (witness_regular n) (witness_countable n)
    obtain ⟨a,ha,hb⟩ := h _ _ hr hc
    apply (witness_iff_generators ha).mp
    intro Z
    obtain ⟨j⟩ := hb (g Z)
    let t : ↥(Fiber (witness (n := n)) (range a) Z) →
        ↥(Fiber (g ∘ witness) (range a) (g Z)) :=
      fun u => ⟨u.val,u.property.1,congrArg g u.property.2⟩
    have ti : Injective t := fun _ _ eq => Subtype.ext
      (congrArg (fun x : ↥(Fiber (g ∘ witness) (range a) (g Z)) => x.val) eq)
    exact ⟨(Embedding.mk t ti).trans j⟩
  · intro h Y f hf hc
    obtain ⟨c,hs,_,key⟩ := simultaneous_generator_bound (k := fun _ : Unit => n)
      (Out := fun _ => Y) (f := fun _ => f) identity_copy (fun _ => hf) (fun _ => hc)
    exact ⟨c,hs,key () b h⟩

theorem prescribed_optimal (ha : Subcopy a) :
    Achievable.{v} n b ↔ Bounded (witness (n := n)) (range a) b :=
  achievable_iff_generators.trans (witness_iff_generators ha).symm

theorem exact_least_criterion (n : ℕ) :
    IsLeast {b | Achievable.{v} n b} (R n) ↔ IsLeast {b | GeneratorBound n b} (R n) := by
  have eq : {b | Achievable.{v} n b} = {b | GeneratorBound n b} :=
    Set.ext fun _ => achievable_iff_generators
  rw [eq]

/-- The sharp bounds and the extremizers, on one thinning inside the
specified image, with precisely the three original finite input types. -/
theorem sharpMultiplicity_prescribed (bound : CountBound) (extreme : CountExtremal)
    (values : InitialValues) (ha : Subcopy a)
    {I : Type} [Countable I] {k : I → ℕ} {Out : I → Type v}
    {f : ∀ i, NSet Large (k i) → Out i} (pos : ∀ i, 0 < k i)
    (hf : ∀ i, Regular (f i)) (hc : ∀ i, CountableFibers (f i)) :
    ∃ c, Subcopy c ∧ range c ⊆ range a ∧
      (∀ i, Bounded (f i) (range c) (R (k i)) ∧
        (k i = 2 ∨ k i = 3 → InjectiveOn (f i) (range c))) ∧
      (∀ n : ℕ, 0 < n →
        ∃ Z, Nonempty (↥(Fiber (witness (n := n)) (range c) Z) ≃ Fin (R n))) ∧
      ¬ InjectiveOn (witness (n := 4)) (range c) := by
  obtain ⟨c,hs,sub,h⟩ := simultaneous_generator_bound (f := f) ha hf hc
  obtain ⟨_,hw,_,_,h4⟩ := sharpMultiplicity_ordinary.{v} Copy.colors Copy.unary bound extreme values
  refine ⟨c,hs,sub,fun i => ?_,fun m hm => (hw m hm).2.2.2.2 c hs,h4 c hs⟩
  have hi := h i (R (k i)) (fun Z hz _ => bound _ (pos i) Z hz)
  refine ⟨hi,fun h23 => one_injective ?_⟩
  have r : R 2 = 1 ∧ R 3 = 1 := by
    simp only [InitialValues,List.cons.injEq,and_true] at values
    exact ⟨values.2.1,values.2.2.1⟩
  have one : R (k i) = 1 := h23.elim (fun e => (congrArg R e).trans r.1)
    (fun e => (congrArg R e).trans r.2)
  exact one ▸ hi

/-- All clauses of the earlier ordinary receiver now depend only on its
unchanged finite counting and numerical inputs. -/
theorem sharpMultiplicity_of_finite
    (bound : CountBound) (extreme : CountExtremal) (values : InitialValues) :
    (∀ (I : Type) [Countable I] (m : I → ℕ) (Y : I → Type v)
        (f : ∀ i, NSet Large (m i) → Y i),
      (∀ i, 0 < m i) → (∀ i, Regular (f i)) → (∀ i, CountableFibers (f i)) →
      ∃ e, IsCopy e ∧ ∀ i, Bounded (f i) (range e) (R (m i)) ∧
        (m i = 2 ∨ m i = 3 → InjectiveOn (f i) (range e))) ∧
    (∀ n : ℕ, 0 < n → IsLeast {b | Achievable.{v} n b} (R n) ∧
      Regular (witness (n := n)) ∧ CountableFibers (witness (n := n)) ∧
      Bounded (witness (n := n)) univ (R n) ∧
      ∀ a, Subcopy a → ∃ Z, Nonempty (↥(Fiber (witness (n := n)) (range a) Z) ≃ Fin (R n))) ∧
    InitialValues ∧ Bounded (witness (n := 4)) univ 4 ∧
    ∀ a, Subcopy a → ¬ InjectiveOn (witness (n := 4)) (range a) :=
  sharpMultiplicity_ordinary Copy.colors Copy.unary bound extreme values

end
end IU324
