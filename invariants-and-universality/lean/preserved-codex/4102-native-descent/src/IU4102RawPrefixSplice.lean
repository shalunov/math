import IU4102PrefixLocality
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def SpliceRawStage (u D₀ D₁ i f : V) : Prop :=
  (i ∈ u ∧ val D₀ i f) ∨ (i ∉ u ∧ val D₁ i f)

def spliceRawStageF (u D₀ D₁ i f : Nat) : F :=
  alt (both (.mem i u) (valF D₀ i f))
    (both (.imp (.mem i u) .bot) (valF D₁ i f))

theorem spliceRawStageS (s : Nat → V) (u D₀ D₁ i f : Nat) :
    sat (spliceRawStageF u D₀ D₁ i f) s ↔ SpliceRawStage (s u) (s D₀) (s D₁) (s i) (s f) := by
  simp only [spliceRawStageF,SpliceRawStage,orS,andS,sat,valS,Not]

/-- Splice the same literal raw fixed prefix and a physical
completion, before interpreting values in the actual address tree. -/
theorem actualRawPrefixSplice (H : ZF V) {w a u D₀ D₁ : V}
    (D0 : RawAddressData w a D₀) (D1 : RawAddressData w a D₁) :
    ∃ D, RawAddressData w a D ∧
      ∀ i f, val D i f ↔ i ∈ a ∧ SpliceRawStage u D₀ D₁ i f := by
  obtain ⟨D,gD,ed⟩ := makeGraph H ⟨a,fun _ => Iff.rfl⟩ (SpliceRawStage u D₀ D₁)
    (ex (both (pairF 1 2 0) (spliceRawStageF 3 4 5 2 0)))
    (push u (push D₀ fun _ => D₁)) (by intros; simp only [exS,andS,pairS,spliceRawStageS,push])
    (fun _ _ _ _ => trivial) (by
      intro i ia
      by_cases iu : i ∈ u
      · obtain ⟨f,e⟩ := D0.family.2 i ia
        exact ⟨f,fun x => ⟨fun h => h.elim (fun h' => (e x).mp h'.2) (fun h' => (h'.1 iu).elim),
          fun same => .inl ⟨iu,(e x).mpr same⟩⟩⟩
      · obtain ⟨f,e⟩ := D1.family.2 i ia
        exact ⟨f,fun x => ⟨fun h => h.elim (fun h' => (iu h'.1).elim) (fun h' => (e x).mp h'.2),
          fun same => .inr ⟨iu,(e x).mpr same⟩⟩⟩)
  refine ⟨D,⟨gD,?_ ,?_ ,?_⟩,ed⟩
  · intro i f v zi
    exact ((ed i f).mp v).2.elim (fun x => D0.base i f x.2 zi) (fun x => D1.base i f x.2 zi)
  · intro i j f v si
    exact ((ed i f).mp v).2.elim (fun x => D0.successor i j f x.2 si) (fun x => D1.successor i j f x.2 si)
  · intro i f v li
    exact ((ed i f).mp v).2.elim (fun x => D0.limit i f x.2 li) (fun x => D1.limit i f x.2 li)

theorem rawSplicePrefix {a u D₀ D₁ D : V}
    (ed : ∀ i f, val D i f ↔ i ∈ a ∧ SpliceRawStage u D₀ D₁ i f) :
    ∀ i, i ∈ a → i ∈ u → ∀ f, val D i f ↔ val D₀ i f := by
  intro i ia iu f
  exact (ed i f).trans ⟨fun ⟨_,s⟩ => s.elim And.right (fun h => (h.1 iu).elim),
    fun x => ⟨ia,.inl ⟨iu,x⟩⟩⟩

theorem rawSpliceTail {a u D₀ D₁ D : V}
    (ed : ∀ i f, val D i f ↔ i ∈ a ∧ SpliceRawStage u D₀ D₁ i f) :
    ∀ i, i ∈ a → i ∉ u → ∀ f, val D i f ↔ val D₁ i f := by
  intro i ia iu f
  exact (ed i f).trans ⟨fun ⟨_,s⟩ => s.elim (fun h => (iu h.1).elim) And.right,
    fun x => ⟨ia,.inr ⟨iu,x⟩⟩⟩

end IU4102.Native
