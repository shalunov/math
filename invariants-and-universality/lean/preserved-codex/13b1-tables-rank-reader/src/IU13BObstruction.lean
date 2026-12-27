import IU13BNonreduction

/-! The public two-game theorem applied to the rank obstruction.
No strategy existence or catch-all stage hypothesis is assumed. -/
noncomputable section
namespace IU13B.Rank
open MeasureTheory GaleStewartGame InvariantsUniversality.BT13B
open InvariantsUniversality.BorelWadge
variable (e : List ℕ ≃ ℕ)

def Decided (D : Set Square) : Prop :=
  ∃ (p : Player) (s : Strategy full p), s.pre.IsWinning (G := game (IF e) D)

def Escapes (D : Set Square) : Prop :=
  ∃ f : C → Square, Continuous f ∧ (cantorWF e = f ⁻¹' D ∨ cantorWF e = f ⁻¹' Dᶜ) ∧
    ∀ s : Stage, table e f ∉ s.M

def Obstruction (D : Set Square) : Prop :=
  ¬ Decided e D ∨ ¬ Decided e Dᶜ ∨ Escapes e D

theorem alternative {D : Set Square} (d : Traces D) (bad : ¬ MeasurableSet D) :
    Obstruction e D := by
  unfold Obstruction
  by_cases a : Decided e D
  · obtain ⟨p,s,hs⟩ := a
    right
    by_cases b : Decided e Dᶜ
    · obtain ⟨q,t,ht⟩ := b
      right
      by_contra h
      apply bad
      apply sameStage_twoWadge_measurable e D p q s t hs ht
      · rintro ⟨f,hf,k⟩
        exact h ⟨f,hf,Or.inl k,excludes e d hf k⟩
      · rintro ⟨f,hf,k⟩
        exact h ⟨f,hf,Or.inr k,excludes e d.compl hf k⟩
    · exact Or.inl b
  · exact Or.inl a

theorem cantor_failure {D : Set Square}
    (hs : ∀ z : C, MeasurableSet {y | (z,y) ∈ D})
    (ht : ∀ v : C → C, Continuous v → MeasurableSet {x | (x, v x) ∈ D})
    (bad : ¬ MeasurableSet D) : Obstruction e D :=
  alternative e (cantor hs ht) bad

theorem line_failure {D : Set (ℝ × ℝ)}
    (hs : ∀ z : ℝ, MeasurableSet {y | (z,y) ∈ D})
    (ht : ∀ v : ℝ → ℝ, Continuous v → MeasurableSet {x | (x, v x) ∈ D})
    (bad : ¬ MeasurableSet D) :
    ∃ n, ¬ MeasurableSet (Line.realPull D n) ∧ Obstruction e (Line.realPull D n) := by
  obtain ⟨n,h⟩ := not_forall.mp (mt (Line.of_realPull D) bad)
  exact ⟨n,h,alternative e (line hs ht n) h⟩

theorem khezeli_failure
    (bad : (∃ A : Set (ℝ × ℝ), (∀ x : ℝ, MeasurableSet {y | (x,y) ∈ A}) ∧
      (∀ μ : ℝ → Measure ℝ, (∀ x, μ x Set.univ = 1) →
        (∀ S : Set ℝ, MeasurableSet S → Measurable fun x => μ x S) →
        Measurable fun x => μ x {y | (x,y) ∈ A}) ∧ ¬ MeasurableSet A) ∨
      (∃ f : ℝ → ℝ, (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x | f x = g x}) ∧
        ¬ Measurable f)) :
    ∃ D : Set Square, Traces D ∧ ¬ MeasurableSet D ∧ Obstruction e D := by
  obtain ⟨D,hs,ht,hb⟩ := Khezeli.counterexample_transfer bad
  exact ⟨D,cantor hs ht,hb,cantor_failure e hs ht hb⟩

end IU13B.Rank
