import IUIndex

/-! Closed witnesses with Borel lifts. A closed presentation of an analytic
projection alone does not ensure a given Borel family of witnesses lifts
measurably. The induction here preserves the witnesses explicitly. -/
namespace IUA11.Choice
open Set MeasureTheory GH
set_option synthInstance.maxSize 4096
noncomputable section
variable {Z : Type} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private def Presented (S : Set Z) :=
  ∃ (F : Set (Z × Par)) (f : Z → Par), IsClosed F ∧ Measurable f ∧
    (∀ z w, (z,w) ∈ F → z ∈ S) ∧ ∀ z ∈ S, (z,f z) ∈ F

omit [PolishSpace Z] [BorelSpace Z] in
private theorem ofClosed {S : Set Z} (h : IsClosed S) : Presented S :=
  ⟨Prod.fst ⁻¹' S,fun _ => 0, h.preimage continuous_fst,measurable_const,
    fun _ _ h => h, fun _ h => h⟩

omit [PolishSpace Z] [BorelSpace Z] in
private theorem union {S : ℕ → Set Z} (hm : ∀ n, MeasurableSet (S n))
    (h : ∀ n, Presented (S n)) : Presented (⋃ n, S n) := by
  classical
  choose F f hc hf hs ht using h
  let p (n : ℕ) (z : Z) := z ∈ S n ∨ z ∉ ⋃ k, S k
  have hp (n : ℕ) : MeasurableSet {z | p n z} := (hm n).union (MeasurableSet.iUnion hm).compl
  have hex (z : Z) : ∃ n, p n z := by
    by_cases h : z ∈ ⋃ k, S k
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨n,Or.inl hn⟩
    exact ⟨0,Or.inr h⟩
  let j (z : Z) := Nat.find (hex z)
  have hj : Measurable j := measurable_find hex hp
  let g (z : Z) : Par := fun i => Nat.casesOn i (j z) (fun k => f (j z) z k)
  have hg : Measurable g := by
    refine Measurable.of_eval fun i => ?_
    cases i with
    | zero => exact hj
    | succ i =>
      have h : Measurable (fun z => f (j z) z) := Measurable.find hf hp hex
      exact h.eval
  let L (q : Z × Par) := (q.1,fun n => q.2 (n+1))
  have hl : Continuous L := by unfold L; fun_prop
  refine ⟨{q | ∀ n, q.2 0 ≠ n ∨ L q ∈ F n},g,?_,hg,?_,?_⟩
  · rw [ofPred_forall]
    refine isClosed_iInter fun n => ?_
    rw [ofPred_or]
    have hne : IsClosed {q : Z × Par | q.2 0 ≠ n} :=
      (isClosed_discrete {k : ℕ | k ≠ n}).preimage (f := fun q : Z × Par => q.2 0) (by fun_prop)
    exact hne.union ((hc n).preimage hl)
  · intro z w hw
    exact mem_iUnion.mpr ⟨w 0,hs _ _ _ ((hw (w 0)).resolve_left (not_not.mpr rfl))⟩
  · intro z hz n
    by_cases e : j z = n
    · subst n
      exact Or.inr (ht (j z) z ((Nat.find_spec (hex z)).resolve_right (not_not.mpr hz)))
    exact Or.inl e

omit [PolishSpace Z] [BorelSpace Z] in
private theorem inter {S : ℕ → Set Z} (h : ∀ n, Presented (S n)) :
    Presented (⋂ n, S n) := by
  choose F f hc hf hs ht using h
  let g (z : Z) (k : ℕ) := f (Nat.unpair k).1 z (Nat.unpair k).2
  let L (n : ℕ) (q : Z × Par) := (q.1,fun k => q.2 (Nat.pair n k))
  have hl (n) : Continuous (L n) := by unfold L; fun_prop
  refine ⟨{q | ∀ n, L n q ∈ F n},g,?_,Measurable.of_eval (fun k => (hf _).eval),?_,?_⟩
  · rw [ofPred_forall]
    exact isClosed_iInter fun n => (hc n).preimage (hl n)
  · exact fun z w hw => mem_iInter.mpr fun n => hs n _ _ (hw n)
  · intro z hz n
    simpa [L,g] using ht n z (mem_iInter.mp hz n)

private theorem ofMeasurable {S : Set Z} (h : MeasurableSet S) : Presented S := by
  suffices pair : Presented S ∧ Presented Sᶜ from pair.1
  revert S
  apply MeasurableSet.induction_on_open
  · intro U hu
    refine ⟨?_,ofClosed hu.isClosed_compl⟩
    obtain ⟨f,hf,he⟩ := hu.isClosed_compl.isGδ.eq_iInter_nat
    rw [← compl_compl U,he,compl_iInter]
    exact union (fun n => (hf n).isClosed_compl.measurableSet) (fun n => ofClosed (hf n).isClosed_compl)
  · intro S _ ih
    rw [compl_compl]
    exact ih.symm
  · intro f _ hf ih
    rw [compl_iUnion]
    exact ⟨union hf (fun i => (ih i).1), inter (fun i => (ih i).2)⟩

/-- A universal diagonal section for Borel relations. The witness `k`
transports any supplied witness measurably through the closed presentation. -/
theorem program {E W : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace W] [StandardBorelSpace W] [Uncountable W] :
    ∃ (F : Set (Par × Par)) (d : Par → E → Par), IsClosed F ∧
      Measurable (Function.uncurry d) ∧
      ∀ R : Set (Par × E × W), MeasurableSet R →
      ∃ (q : Par) (k : E × W → Par), Measurable k ∧
       (∀ z w, (d q z,w) ∈ F → ∃ v, (q,z,v) ∈ R) ∧
        ∀ z v, (q,z,v) ∈ R → (d q z,k (z,v)) ∈ F := by
  have := par_large
  have : Uncountable (Par × E) := Function.Injective.uncountable
    (f := fun p : Par => (p,Classical.arbitrary E)) (fun _ _ h => congrArg Prod.fst h)
  let e : Par ≃ᵐ Par × E := PolishSpace.measurableEquivOfNotCountable not_countable not_countable
  let b : Par ≃ᵐ W := PolishSpace.measurableEquivOfNotCountable not_countable not_countable
  obtain ⟨U,hu,hU⟩ := universal_closed ((Par × Par) × Par)
  let read (p : Par × Par) := ((split p.1).1, ((split p.1).2,(split p.2).1), (split p.2).2)
  let d (q : Par) (z : E) := split.symm (q,e.symm (q,z))
  have hr : Continuous read := by unfold read; fun_prop
  have hd : Measurable (Function.uncurry d) :=
    split.symm.continuous.measurable.comp (measurable_fst.prodMk e.symm.measurable)
  refine ⟨read ⁻¹' U,d,hu.preimage hr,hd,?_⟩
  intro R hR
  let trans (p : Par × Par) := ((e p.1).1,(e p.1).2,b p.2)
  have he : Measurable (fun p : Par × Par => e p.1) := e.measurable.comp measurable_fst
  have hm : Measurable trans := he.fst.prodMk (he.snd.prodMk (b.measurable.comp measurable_snd))
  obtain ⟨G,g,hG,hg,hs,ht⟩ := ofMeasurable (hR.preimage hm)
  obtain ⟨q,hq⟩ := hU G hG
  let back (p : E × W) := (e.symm (q,p.1),b.symm p.2)
  have hb : Measurable back :=
    (e.symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      (b.symm.measurable.comp measurable_snd)
  let k (p : E × W) := split.symm ((back p).2,g (back p))
  have hk : Measurable k := split.symm.continuous.measurable.comp (hb.snd.prodMk (hg.comp hb))
  refine ⟨q,k,hk,?_,?_⟩
  · intro z w hw
    simp only [mem_preimage,read,d,Homeomorph.apply_symm_apply,hq] at hw
    refine ⟨b (split w).1,?_⟩
    simpa [trans] using hs _ _ hw
  · intro z v hv
    simp only [mem_preimage,read,d,k,back,Homeomorph.apply_symm_apply,hq]
    exact ht _ (by simpa [trans] using hv)

end
end IUA11.Choice
