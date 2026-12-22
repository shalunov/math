module

public import OrdinalStability
public import TerminalCompletion

@[expose] public section

open Set Order Function MeasureTheory
open scoped Ordinal

namespace InvariantsUniversality.HKLOrdinal

open HKLColoring HKLTerminal HKLSuccessor

/-- The one fixed palette. Each individual stage only uses colors whose birth
ordinal lies strictly below that stage. -/
structure Palette where
  born : Ordinal.{0}
  index : ℕ

instance : MeasurableSpace Palette := ⊤
instance : DiscreteMeasurableSpace Palette := ⟨fun _ => trivial⟩

abbrev OState {X : Type*} [MeasurableSpace X] (E : Setoid X) (G : Set (X × X)) :=
  State (C := Palette) E G

def Supported {X : Type*} [MeasurableSpace X] {E : Setoid X} {G : Set (X × X)}
    (a : Stage) (s : OState E G) : Prop :=
  ∀ x : ↥(s.liveᶜ), (s.color.value x).born < a.val

structure Extends {X : Type*} [MeasurableSpace X] {E : Setoid X} {G : Set (X × X)}
    (prev next : OState E G) : Prop where
  coarseLe : next.coarse ≤ prev.coarse
  liveLe : next.live ⊆ prev.live
  sameColor : ∀ x : ↥(prev.liveᶜ),
    next.color.value ⟨x.val,fun hx => x.property (liveLe hx)⟩ = prev.color.value x

theorem Extends.refl {X : Type*} [MeasurableSpace X] {E : Setoid X} {G : Set (X × X)}
    (s : OState E G) : Extends s s :=
  ⟨le_rfl,Subset.rfl,fun _ => rfl⟩

theorem Extends.trans {X : Type*} [MeasurableSpace X] {E : Setoid X} {G : Set (X × X)}
    {p q r : OState E G} (hp : Extends p q) (hq : Extends q r) : Extends p r := by
  refine ⟨hq.coarseLe.trans hp.coarseLe,hq.liveLe.trans hp.liveLe,?_⟩
  intro x
  exact (hq.sameColor ⟨x.val,fun hx => x.property (hp.liveLe hx)⟩).trans (hp.sameColor x)

theorem Extends.keeps_terminal {X : Type*} [MeasurableSpace X]
    {E : Setoid X} {G : Set (X × X)} {p q : OState E G} (h : Extends p q)
    (D : Diagram X) (a : ApproxIndex) :
    IsTerminal D p.coarse p.live a → IsTerminal D q.coarse q.live a := by
  intro ht u hu l hl
  exact ht u hu l (hl.weaken h.coarseLe h.liveLe)

def freshAt (a : Stage) (n : ℕ) : Palette := ⟨a.val,n⟩

def initial {X : Type*} [MeasurableSpace X] (E : Setoid X) (G : Set (X × X)) :
    OState E G := by
  let all : Setoid X := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
  refine ⟨all,univ,fun _ _ _ => trivial,?_,MeasurableSet.univ,?_⟩
  · exact ⟨fun _ => fun _ => false,measurable_const,fun _ _ => iff_of_true rfl trivial⟩
  · exact ⟨fun _ => freshAt start 0,measurable_const,fun x _ _ => (x.property trivial).elim⟩

theorem initial_supported {X : Type*} [MeasurableSpace X] (E : Setoid X) (G : Set (X × X)) :
    Supported start (initial E G) := fun x => (x.property trivial).elim

theorem supported_successor {X : Type*} [MeasurableSpace X] {E : Setoid X} {G : Set (X × X)}
    (a : Stage) {p q : OState E G} {D : Diagram X} {enum : ℕ → ApproxIndex}
    (hp : Supported a p) (step : Transition D p q enum id (freshAt a)) :
    Extends p q ∧ Supported (advance a) q := by
  refine ⟨⟨step.coarseLe,step.liveLe,step.oldExact⟩,?_⟩
  intro x
  by_cases hx : x.val ∈ p.live
  · obtain ⟨n,hn,-⟩ := step.freshExact x hx
    rw [hn]
    exact lt_succ _
  · have hEq : q.color.value x = p.color.value ⟨x.val,hx⟩ := step.oldExact ⟨x.val,hx⟩
    rw [hEq]
    exact (hp ⟨x.val,hx⟩).trans (lt_succ _)

theorem supported_transition_exists {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {E : Setoid X} {G : Set (X × X)}
    {D : Diagram X} (P : Context D E G) {enum : ℕ → ApproxIndex} (he : Surjective enum)
    (a : Stage) {p : OState E G} (hp : Supported a p) :
    ∃ q, Nonempty (Transition D p q enum id (freshAt a)) := by
  refine exists_transition_fixed_palette P p he (measurable_of_countable _)
    (fun n m h => congrArg Palette.index h) ?_
  intro x n h
  have hh : (p.color.value x).born = a.val := congrArg Palette.born h
  exact (hp x).ne hh

/-- The literal countable-limit equations, including coherence against *every*
earlier stage. -/
def LimitGeometry {X : Type*} [MeasurableSpace X] {E : Setoid X} {G : Set (X × X)}
    {a : Stage} (below : Iio a → OState E G) (s : OState E G) : Prop :=
  s.coarse = chainCoarse below ∧ s.live = chainLive below ∧ ∀ b, Extends (below b) s

theorem limit_exists {X : Type*} [MeasurableSpace X] {E : Setoid X} {G : Set (X × X)}
    {a : Stage} (hn : a ≠ start) (below : Iio a → OState E G) (hc : Chain below) :
    ∃ s, LimitGeometry below s := by
  let : Nonempty (Iio a) := ⟨⟨start,start_lt_of_ne hn⟩⟩
  obtain ⟨enum,he⟩ := exists_surjective_nat (Iio a)
  obtain ⟨s,hc',hl',hcol⟩ := exists_countable_chain_limit below hc he
  refine ⟨s,hc',hl',fun b => ⟨?_,?_,hcol b⟩⟩
  · rw [hc']
    exact Setoid.le_def.mpr fun hxy => hxy b
  · rw [hl']
    exact chainLive_subset _ b

theorem limit_supports {X : Type*} [MeasurableSpace X] {E : Setoid X} {G : Set (X × X)}
    {a : Stage} {below : Iio a → OState E G} {s : OState E G}
    (h : LimitGeometry below s) (hOld : ∀ b, Supported b.val (below b)) :
    Supported a s := by
  classical
  intro x
  have hm : ¬ ∀ b, x.val ∈ (below b).live := by
    intro hb
    apply x.property
    have hv : x.val ∈ chainLive below := mem_iInter.mpr hb
    exact Eq.mp (congrArg (fun A : Set X => x.val ∈ A) h.2.1.symm) hv
  obtain ⟨b,hb⟩ := not_forall.mp hm
  have he : s.color.value x = (below b).color.value ⟨x.val,hb⟩ :=
    (h.2.2 b).sameColor ⟨x.val,hb⟩
  rw [he]
  exact (hOld b ⟨x.val,hb⟩).trans b.property

end InvariantsUniversality.HKLOrdinal
end
