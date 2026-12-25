import Constituents
import Closure

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u y

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Close a suborder under a chosen extension for each of the countably many
    dense tests certifying an eventuality. -/
theorem trace_bank {g : Path P → Prop} (hg : ∀ᶠ a in gen P, g a) :
    ∃ f : P → Set P, (∀ p, (f p).Countable) ∧
    ∀ M : Set P, (∀ p ∈ M, f p ⊆ M) → ∀ᶠ a in gen M, g a.up := by
  obtain ⟨d,hd,h⟩ := gen_iff.mp hg
  choose w hw dw using fun i => (hd i).2
  refine ⟨fun p => Set.range (fun i => w i p), fun _ => countable_range _, ?_⟩
  intro M closed
  refine gen_iff.mpr ⟨fun i => Subtype.val ⁻¹' d i, ?_,fun a ha => h a.up ha⟩
  intro i
  refine ⟨fun _ _ le mem => (hd i).1 le mem, ?_⟩
  intro p
  exact ⟨⟨w i p.val,closed p.val p.property (mem_range_self i)⟩,hw i p.val,dw i p.val⟩

/-- Only the countably many generating sets on Y require closure witnesses. -/
theorem Name.trace {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y] {t : Path P → Y}
    (ht : Name t) : ∃ f : P → Set P, (∀ p, (f p).Countable) ∧
    ∀ M : Set P, (∀ p ∈ M, f p ⊆ M) → Name (fun a : Path M => t a.up) := by
  have pick (i : ℕ) : ∃ s : Set P, IsLowerSet s ∧
      ∀ᶠ a in gen P, t a ∈ MeasurableSpace.natGeneratingSequence Y i ↔ a.Hit s :=
    ht _ (MeasurableSpace.measurableSet_natGeneratingSequence i)
  choose s ls hs using pick
  obtain ⟨f,hf,good⟩ := trace_bank (eventually_countable_forall.mpr hs)
  refine ⟨f,hf,?_⟩
  intro M closed
  apply name_of_measurable
  rw [← MeasurableSpace.generateFrom_natGeneratingSequence Y]
  apply measurable_generateFrom
  rintro _ ⟨i,rfl⟩
  exact ⟨Subtype.val ⁻¹' s i,fun _ _ le mem => ls i le mem,
    (good M closed).mono fun _ h => h i⟩

/-- Reflect a product bank to M × Q by keeping a witness in M for each q in Q. -/
theorem product_trace {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (hq : #Q ≤ κ)
    {g : Path (P × Q) → Prop} (hg : ∀ᶠ a in gen (P × Q), g a) :
    ∃ f : P → Set P, (∀ p, #(f p) ≤ κ) ∧ ∀ M : Set P, (∀ p ∈ M, f p ⊆ M) →
    ∀ᶠ a in gen (M × Q), g (a.fst.up.pair a.snd) := by
  obtain ⟨d,hd,h⟩ := gen_iff.mp hg
  choose w hw dw using fun i => (hd i).2
  let f (p : P) (q : Q) := Set.range (fun i => (w i (p,q)).1)
  refine ⟨fun p => ⋃ q, f p q, ?_, ?_⟩
  · intro p
    apply small_union hk (f p) (Cardinal.lift_le.mpr hq)
    exact fun q => (Cardinal.le_aleph0_iff_set_countable.mpr (countable_range _)).trans hk
  · intro M closed
    let e (p : M × Q) : P × Q := (p.1.val,p.2)
    refine gen_iff.mpr ⟨fun i => e ⁻¹' d i, ?_,fun a ha => h _ ha⟩
    intro i
    refine ⟨fun _ _ le mem => (hd i).1 le mem, ?_⟩
    rintro ⟨p,q⟩
    have mem : (w i (p.val,q)).1 ∈ M :=
      closed _ p.property (mem_iUnion.mpr ⟨q,mem_range_self i⟩)
    exact ⟨(⟨_,mem⟩,(w i (p.val,q)).2),hw i (p.val,q),dw i (p.val,q)⟩

end
end Pins
#print axioms Pins.Name.trace
#print axioms Pins.product_trace
