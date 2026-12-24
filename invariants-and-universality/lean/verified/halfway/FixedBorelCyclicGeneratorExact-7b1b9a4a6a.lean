module
public import FiniteBorelPaletteReaderExact
public import PackedCyclicBorelEvalExact
public import BorelLeastOrderExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code Cardinal
open Function Set MeasureTheory Cardinal
open KunenBorel IU.Root.Ch17.JointGroups LevelDivision.Code
noncomputable section

theorem measurable_nsmul_uncurried {D : Type*} [AddCommGroup D] [MeasurableSpace D]
    (ha : Measurable (fun z : D×D => z.1+z.2)) : Measurable (fun z : ℕ×D => z.1 • z.2) :=
  measurable_countable_cases Prod.fst measurable_fst (fun n z => n • z.2)
    (fun n => (measurable_nsmul_fixed ha n).comp measurable_snd)

theorem clipped_cyclic_palette {A : Type} (hA : ℵ₀ ≤ #A) (hAc : #A ≤ Cardinal.continuum)
    (hK : Kunen A) (n : ℕ) (Tag : Fin (n+1) → Type)
    [∀ i, MeasurableSpace (Tag i)] (o : ∀ i, Tag i → ℕ)
    (ho : ∀ i, Measurable (o i))
    {D : Type} [AddCommGroup D] [MeasurableSpace D] [StandardBorelSpace D]
    (ha : Measurable (fun z : D×D => z.1+z.2)) :
    ∃ b : ((i : Fin (n+1)) → Tag i × Cantor) → D, Measurable b ∧
      (∀ z i, o i (z i).1 • b z = 0) ∧
      (∀ (X : Fin (n+1) → Type), (∀ i, #(X i) ≤ #A) →
        ∀ t : ((i : Fin (n+1)) → X i) → D,
        ∀ tags : ∀ i, X i → Tag i,
          (∀ z i, o i (tags i (z i)) • t z = 0) →
          ∃ p : ∀ i, X i ↪ Cantor,
            ∀ z, b (fun i => (tags i (z i),p i (z i))) = t z) := by
  obtain ⟨E,hE,hU⟩ := finite_borel_palette_reader hA hAc hK n D
  let J := (i : Fin (n+1)) → Tag i × Cantor
  let b₀ (z : J) := E (fun i => (z i).2)
  have hb₀ : Measurable b₀ := hE.comp (Measurable.of_eval
    (fun i => (measurable_pi_apply i).snd))
  let ok : Set J := {z | ∀ i, o i (z i).1 • b₀ z = 0}
  have hok : MeasurableSet ok := by
    apply measurable_forall
    intro i
    have h : Measurable (fun z : J => o i (z i).1) := (ho i).comp ((measurable_pi_apply i).fst)
    exact measurableSet_eq_fun ((measurable_nsmul_uncurried ha).comp (h.prodMk hb₀)) measurable_const
  let b (z : J) := if z ∈ ok then b₀ z else 0
  refine ⟨b,Measurable.ite hok hb₀ measurable_const,?_,?_⟩
  · intro z i
    by_cases hz : z ∈ ok
    · change o i (z i).1 • (if z ∈ ok then b₀ z else 0) = 0
      rw [ite_eq_left hz]
      exact hz i
    · simp [b,hz]
  · intro X hX t tags ht
    obtain ⟨p,hp⟩ := hU X hX t
    refine ⟨p,fun z => ?_⟩
    let v (i : Fin (n+1)) := (tags i (z i),p i (z i))
    have e : b₀ v = t z := hp z
    have hv : v ∈ ok := by
      intro i
      rw [e]
      exact ht z i
    change (if v ∈ ok then b₀ v else 0) = t z
    rw [ite_eq_left hv,e]

theorem fixed_borel_cyclic_generator_receiver {A : Type} (hA : ℵ₀ ≤ #A) (hAc : #A ≤ Cardinal.continuum)
    (hK : Kunen A) (n : ℕ) (Tag : Fin (n+1) → Type)
    [∀ i, MeasurableSpace (Tag i)] (o : ∀ i, Tag i → ℕ)
    (ho : ∀ i, Measurable (o i))
    {D : Type} [AddCommGroup D] [MeasurableSpace D] [StandardBorelSpace D]
    (ha : Measurable (fun z : D×D => z.1+z.2)) (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) :
    let I (i : Fin (n+1)) := Tag i × Cantor
    let O (i : Fin (n+1)) (z : I i) := o i z.1
    ∃ F : MultilinearMap ℤ (MultiCyclicAxes O) D,
      Measurable (fun p : ∀ i, LevelDivision.Code.Raw (I i) ℤ =>
        F (fun i => Coordinates.cyclicPack (O i) (LevelDivision.Code.pack (p i)))) ∧
      (∀ (X : Fin (n+1) → Type), (∀ i, #(X i) ≤ #A) →
        ∀ t : ((i : Fin (n+1)) → X i) → D,
        ∀ tags : ∀ i, X i → Tag i,
          (∀ z i, o i (tags i (z i)) • t z = 0) →
          ∃ p : ∀ i, X i ↪ Cantor,
            ∀ z, F (multicyclicGenerator O (fun i => (tags i (z i),p i (z i)))) = t z) := by
  dsimp only
  obtain ⟨b,hb,hbo,hbU⟩ := clipped_cyclic_palette hA hAc hK n Tag o ho ha
  let O (i : Fin (n+1)) (z : Tag i × Cantor) := o i z.1
  obtain ⟨F,hF⟩ := finite_multicyclic_extend (n+1) (fun i => Tag i × Cantor) O b
    (fun j i => by rw [natCast_zsmul]; exact hbo j i)
  refine ⟨F,packedMulticyclic_eval_measurable O b F hF hb ha hs,?_⟩
  intro X hX t tag ht
  obtain ⟨p,hp⟩ := hbU X hX t tag ht
  exact ⟨p,fun z => (hF _).trans (hp z)⟩

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.fixed_borel_cyclic_generator_receiver
