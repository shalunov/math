module

public import OrdinalRecursion

@[expose] public section

open Set Order Function MeasureTheory
open scoped Ordinal

namespace InvariantsUniversality.HKLOrdinal

open HKLColoring HKLTerminal HKLSuccessor

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {E : Setoid X} {G : Set (X × X)} {D : Diagram X}

def terminalLabels (D : Diagram X) (s : OState E G) : Set ApproxIndex :=
  {i | IsTerminal D s.coarse s.live i}

/-- A complete countable-ordinal run and a countable stage beyond every
appearance of a terminal label. Only the terminal labels stabilize.
Both the changing coarse relation and the changing live set are retained
in each exact successor/limit. -/
theorem exists_stabilized_ordinal_run (P : Context D E G) :
    ∃ (enum : ℕ → ApproxIndex) (s : Stage → OState E G) (a : Stage),
      Surjective enum ∧ s start = initial E G ∧
      (∀ b, Supported b (s b)) ∧ Chain s ∧
      (∀ b, Nonempty (Transition D (s b) (s (advance b)) enum id (freshAt b))) ∧
      (∀ b, b ≠ start → (¬ ∃ c, advance c = b) →
        LimitGeometry (fun c : Iio b => s c.val) (s b)) ∧
      ∀ b ≥ a, terminalLabels D (s b) = ⋃ c, terminalLabels D (s c) := by
  obtain ⟨enum,he⟩ := exists_approx_enumeration
  let s := ordinalRun P he
  have hExt {b c : Stage} (h : b ≤ c) : Extends (s b) (s c) := ordinalRun_extends P he h
  have hs : Chain s := ⟨fun _ _ hh => (hExt hh).coarseLe,
    fun _ _ hh => (hExt hh).liveLe,fun hh => (hExt hh).sameColor⟩
  have hMon : Monotone (fun b => terminalLabels D (s b)) :=
    fun _ _ hh i => (hExt hh).keeps_terminal D i
  obtain ⟨a,ha⟩ := countable_label_stabilization _ hMon
  refine ⟨enum,s,a,he,ordinalRun_zero P he,fun b => (ordinalRun_valid P he b).1,
    hs,fun b => ordinalRun_succ P he (ordinalRun_valid P he b).1,?_,ha⟩
  intro b hz hp
  exact ordinalRun_limit P he hz hp ⟨fun _ _ hh => (hExt hh).coarseLe,
    fun _ _ hh => (hExt hh).liveLe,fun hh => (hExt hh).sameColor⟩

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] in
/-- At the stable state, every surviving finite approximation has a
surviving child. Nonterminality alone without stabilization would not give
this fact: it gives an admissible child that might itself be terminal. -/
theorem exists_surviving_child {s t : OState E G} {enum : ℕ → ApproxIndex} {a : Stage}
    (step : Transition D s t enum id (freshAt a))
    (hStable : terminalLabels D s = terminalLabels D t)
    {n : ℕ} {p : Global n} (hp : ¬ Terminal D p s.coarse s.live) :
    ∃ q : Global (n+1), OneStep p q ∧ ¬ Terminal D q s.coarse s.live := by
  classical
  by_contra h
  have hp' : Terminal D p t.coarse t.live := by
    apply step.terminalPropagation n p
    intro q hq
    by_contra hq'
    exact h ⟨q,hq,hq'⟩
  apply hp
  have hin : (⟨n,p⟩ : ApproxIndex) ∈ terminalLabels D t := hp'
  exact mem_of_mem_of_subset hin hStable.ge

/-- Exact input for the later topological fusion. This provides full
admissible locals at every level in one and the same stable state. It
does not claim the limit graph homomorphism. -/
structure FusionInput (D : Diagram X) (s : OState E G) where
  global : (n : ℕ) → Global n
  localWitness : (n : ℕ) → Local D n
  oneStep : ∀ n, OneStep (global n) (global (n+1))
  admissible : ∀ n, Admissible (global n) s.coarse s.live (localWitness n)
  nonterminal : ∀ n, ¬ Terminal D (global n) s.coarse s.live

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] in
theorem exists_fusion_input {s t : OState E G} {enum : ℕ → ApproxIndex} {a : Stage}
    (step : Transition D s t enum id (freshAt a))
    (hStable : terminalLabels D s = terminalLabels D t)
    (p : Global 0) (hp : ¬ Terminal D p s.coarse s.live) :
    ∃ f : FusionInput D s, f.global 0 = p := by
  classical
  let N (n : ℕ) := {p : Global n // ¬ Terminal D p s.coarse s.live}
  have hn (n : ℕ) (u : N n) : ∃ v : N (n+1), OneStep u.val v.val := by
    obtain ⟨v,hv,hnv⟩ := exists_surviving_child step hStable u.property
    exact ⟨⟨v,hnv⟩,hv⟩
  let seq : (n : ℕ) → N n := Nat.rec ⟨p,hp⟩ (fun n u => Classical.choose (hn n u))
  have hseq (n : ℕ) : OneStep (seq n).val (seq (n+1)).val :=
    Classical.choose_spec (hn n (seq n))
  have hL (n : ℕ) : ∃ l : Local D n, Admissible (seq n).val s.coarse s.live l := by
    obtain ⟨x,hx,-⟩ := not_terminal_iff_matching_head_edge.mp (seq n).property
    obtain ⟨l,hl,_⟩ := hx
    exact ⟨l,hl⟩
  exact ⟨⟨fun n => (seq n).val,fun n => Classical.choose (hL n),hseq,
    fun n => Classical.choose_spec (hL n),fun n => (seq n).property⟩,rfl⟩

/-- At the stable stage, either the zero terminal cut gives a total coloring
with a countable range, or an infinite coherent sequence of genuinely
admissible finite diagrams survives. -/
theorem exists_stable_coloring_or_fusion_input (P : Context D E G)
    (hdom : ∀ x, (∃ y, (x,y) ∈ G) → ∃ z, D.point z = x) (p : Global 0) :
    ∃ a : Stage, ∃ s : OState E G, Supported a s ∧
      ((∃ f : X → ℕ, Measurable f ∧ ∀ x y, s.coarse x y →
          (x,y) ∈ G → f x ≠ f y) ∨
        ∃ f : FusionInput D s, f.global 0 = p) := by
  classical
  obtain ⟨enum,s,a,_,_,hSupport,_,hStep,_,hStable⟩ := exists_stabilized_ordinal_run P
  refine ⟨a,s a,hSupport a,?_⟩
  have hSame : terminalLabels D (s a) = terminalLabels D (s (advance a)) :=
    (hStable a le_rfl).trans (hStable (advance a) (lt_advance a).le).symm
  by_cases hz : Terminal D p (s a).coarse (s a).live
  · left
    obtain ⟨f,hf,hproper,hold,hlive⟩ :=
      exists_total_coloring_of_zero_terminal P (s a) p hz hdom
    let τ := (Iio a.val × ℕ) ⊕ Unit
    let : Countable (Iio a.val) := Cardinal.countable_Iio_of_lt_omega_one a.property
    let : Countable τ := inferInstance
    obtain ⟨encode,henc⟩ := exists_injective_nat τ
    have hOldEq (x : X) (hx : x ∉ (s a).live) :
        f x = Sum.inl ((s a).color.value ⟨x,hx⟩) := hold ⟨x,hx⟩
    let tag (x : X) : τ := if hx : x ∈ (s a).live then Sum.inr ()
      else
        let z : ↥((s a).liveᶜ) := ⟨x,hx⟩
        Sum.inl (⟨((s a).color.value z).born,hSupport a z⟩,((s a).color.value z).index)
    let decode (q : τ) : Palette ⊕ ℕ :=
      q.elim (fun j => Sum.inl ⟨j.1.val,j.2⟩) (fun _ => Sum.inr 0)
    have hfactors (x : X) : decode (tag x) = f x := by
      by_cases hx : x ∈ (s a).live
      · simpa only [tag, dite_eq_left hx, decode, Sum.elim_inr] using (hlive x hx).symm
      · rw [hOldEq x hx]
        simp only [tag, dite_eq_right hx, decode, Sum.elim_inl]
    have hMeas : ∀ n, MeasurableSet ((encode ∘ tag) ⁻¹' {n}) := by
      intro n
      by_cases hn : ∃ t, encode t = n
      · obtain ⟨t,ht⟩ := hn
        have hdec : ((encode ∘ tag) ⁻¹' {n}) = f ⁻¹' {decode t} := by
          ext x
          change encode (tag x) = n ↔ f x = decode t
          rw [← ht,← hfactors x]
          constructor
          · exact fun h => congrArg decode (henc h)
          · intro h
            have hInj : Injective decode := by
              intro y z hyz
              cases y with
              | inl y =>
                cases z with
                | inl z =>
                  have hk : (⟨y.1.val,y.2⟩ : Palette) = ⟨z.1.val,z.2⟩ := Sum.inl.inj hyz
                  exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Palette.born hk))
                    (congrArg Palette.index hk))
                | inr z => exact (Sum.inl_ne_inr hyz).elim
              | inr y =>
                cases z with
                | inl z => exact (Sum.inr_ne_inl hyz).elim
                | inr z => cases y; cases z; rfl
            exact congrArg encode (hInj h)
        rw [hdec]
        refine hf (measurableSet_sum_iff.mpr ⟨trivial,?_⟩)
        exact (Set.to_countable _).measurableSet
      · have hEmpty : ((encode ∘ tag) ⁻¹' {n}) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun x hx => hn ⟨tag x,hx⟩
        rw [hEmpty]
        exact MeasurableSet.empty
    refine ⟨encode ∘ tag,measurable_to_countable' hMeas,?_⟩
    intro x y hxy hg h
    exact hproper x y hxy hg ((hfactors x).symm.trans
      ((congrArg decode (henc h)).trans (hfactors y)))
  · right
    obtain ⟨step⟩ := hStep a
    exact exists_fusion_input step hSame p hz

end InvariantsUniversality.HKLOrdinal
end
