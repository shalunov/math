module

public import CumulativeColor
public import AnalyticHeads
public import ColoringArm

@[expose] public section

open Set MeasureTheory Function

namespace InvariantsUniversality.HKLSuccessor

open HKLColoring HKLTerminal

abbrev ApproxIndex := Σ n : ℕ, Global n

theorem exists_approx_enumeration : ∃ f : ℕ → ApproxIndex, Surjective f := by
  have : Nonempty ApproxIndex := ⟨⟨0,⟨fun _ _ => 0,fun _ _ => 0⟩⟩⟩
  exact exists_surjective_nat ApproxIndex

/-- Data at the exact successor interface for Miller's local Theorem 5.
Density and the special choice of even/odd heads are not needed for this
successor; the even head equality and actual decoder ranges are used. -/
structure Context {X : Type*} [TopologicalSpace X] (D : Diagram X)
    (E : Setoid X) (G : Set (X × X)) : Prop where
  pointContinuous : Continuous D.point
  edgeContinuous : ∀ n, Continuous (D.edge n)
  analyticE : AnalyticSet (graphOf E)
  analyticG : AnalyticSet G
  symmetricG : ∀ x y, (x,y) ∈ G → (y,x) ∈ G
  evenHead : ∀ n, n % 2 = 0 → D.head n false = D.head n true
  evenRange : ∀ n, n % 2 = 0 → Set.range (D.edge n) = G
  oddRange : ∀ n, n % 2 ≠ 0 → Set.range (D.edge n) = graphOf E

structure State {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (E : Setoid X) (G : Set (X × X)) where
  coarse : Setoid X
  live : Set X
  coarsens : E ≤ coarse
  smooth : Smooth coarse
  liveBorel : MeasurableSet live
  color : Coloring (C := C) (graphOf coarse ∩ G) liveᶜ

theorem measurable_graph_of_smooth {X : Type*} [MeasurableSpace X] {F : Setoid X}
    (hF : Smooth F) : MeasurableSet (graphOf F) := by
  obtain ⟨f,hf,hsep⟩ := hF
  have hEq : (graphOf F) = {v : X × X | f v.1 = f v.2} := by
    ext v
    exact (hsep v.1 v.2).symm
  rw [hEq]
  exact measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd)

def IsTerminal {X : Type*} (D : Diagram X) (F : Setoid X) (Y : Set X)
    (a : ApproxIndex) : Prop :=
  Terminal D a.2 F Y

/-- Both simultaneous cuts, indexed by the SAME fixed global enumeration.
A non-active cut is empty. -/
structure Cuts {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (D : Diagram X) {E : Setoid X} {G : Set (X × X)}
    (old : State (C := C) E G) (enum : ℕ → ApproxIndex) where
  even : ℕ → Set X
  odd : ℕ → Set X
  evenBorel : ∀ k, MeasurableSet (even k)
  oddBorel : ∀ k, MeasurableSet (odd k)
  evenIndependent : ∀ k, RelIndependent (graphOf old.coarse ∩ G) (even k)
  oddInvariant : ∀ k x, x ∈ odd k → ∀ y, E x y → y ∈ odd k
  evenCover : ∀ k, (enum k).1 % 2 = 0 → IsTerminal D old.coarse old.live (enum k) →
    HeadSet D (enum k).2 old.coarse old.live false ⊆ even k
  oddCover : ∀ k, (enum k).1 % 2 ≠ 0 → IsTerminal D old.coarse old.live (enum k) →
    HeadSet D (enum k).2 old.coarse old.live false ⊆ odd k
  oddAvoid : ∀ k, (enum k).1 % 2 ≠ 0 → IsTerminal D old.coarse old.live (enum k) →
    Disjoint (odd k) (HeadSet D (enum k).2 old.coarse old.live true)
  evenInactive : ∀ k, ¬ ((enum k).1 % 2 = 0 ∧ IsTerminal D old.coarse old.live (enum k)) →
    even k = ∅
  oddInactive : ∀ k, ¬ ((enum k).1 % 2 ≠ 0 ∧ IsTerminal D old.coarse old.live (enum k)) →
    odd k = ∅

/-- Choose every even removal and odd separator simultaneously, without
requiring terminality to be Borel in any uncountable parameter. -/
theorem exists_cuts {X C : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C]
    {D : Diagram X} {E : Setoid X} {G : Set (X × X)}
    (P : Context D E G) (old : State (C := C) E G) (enum : ℕ → ApproxIndex) :
    Nonempty (Cuts D old enum) := by
  classical
  have hF := measurable_graph_of_smooth old.smooth
  have hX := analytic_univ_of_analytic_equivalence P.analyticE
  have evenStep (k : ℕ) : ∃ B : Set X, MeasurableSet B ∧
      RelIndependent (graphOf old.coarse ∩ G) B ∧
      ((enum k).1 % 2 = 0 → IsTerminal D old.coarse old.live (enum k) →
        HeadSet D (enum k).2 old.coarse old.live false ⊆ B) ∧
      (¬ ((enum k).1 % 2 = 0 ∧ IsTerminal D old.coarse old.live (enum k)) → B = ∅) := by
    by_cases h : (enum k).1 % 2 = 0 ∧ IsTerminal D old.coarse old.live (enum k)
    · obtain ⟨B,hsub,hBm,hBi⟩ := exists_even_terminal_borel_cut hX D
        P.pointContinuous P.edgeContinuous hF old.liveBorel P.analyticG P.symmetricG
        (P.evenHead _ h.1) (P.evenRange _ h.1) h.2
      exact ⟨B,hBm,hBi,fun _ _ => hsub,fun hh => (hh h).elim⟩
    · exact ⟨∅,MeasurableSet.empty,fun _ hx => hx.elim,
        fun he ht => (h ⟨he,ht⟩).elim,fun _ => rfl⟩
  have oddStep (k : ℕ) : ∃ B : Set X, MeasurableSet B ∧
      (∀ x ∈ B, ∀ y, E x y → y ∈ B) ∧
      ((enum k).1 % 2 ≠ 0 → IsTerminal D old.coarse old.live (enum k) →
        HeadSet D (enum k).2 old.coarse old.live false ⊆ B) ∧
      ((enum k).1 % 2 ≠ 0 → IsTerminal D old.coarse old.live (enum k) →
        Disjoint B (HeadSet D (enum k).2 old.coarse old.live true)) ∧
      (¬ ((enum k).1 % 2 ≠ 0 ∧ IsTerminal D old.coarse old.live (enum k)) → B = ∅) := by
    by_cases h : (enum k).1 % 2 ≠ 0 ∧ IsTerminal D old.coarse old.live (enum k)
    · obtain ⟨B,hsub,havoid,hBm,hinv⟩ := exists_odd_terminal_invariant_separator D
        P.pointContinuous P.edgeContinuous old.coarsens P.analyticE hF old.liveBorel
        (P.oddRange _ h.1) h.2
      exact ⟨B,hBm,hinv,fun _ _ => hsub,fun _ _ => havoid,fun hh => (hh h).elim⟩
    · exact ⟨∅,MeasurableSet.empty,fun _ hx => hx.elim,
        fun he ht => (h ⟨he,ht⟩).elim,fun he ht => (h ⟨he,ht⟩).elim,fun _ => rfl⟩
  choose even hevB hevI hevC hevOff using evenStep
  choose odd hodB hodI hodC hodA hodOff using oddStep
  exact ⟨⟨even,odd,hevB,hodB,hevI,hodI,hevC,hodC,hodA,hevOff,hodOff⟩⟩

end InvariantsUniversality.HKLSuccessor

end

