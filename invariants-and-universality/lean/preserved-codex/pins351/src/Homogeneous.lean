import SmallRead
import RosterPin
import CountablePin
import Chain

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x y
variable {X : Type x} {Y : Type y} [MeasurableSpace X] [MeasurableSpace Y]

/-- Both colors are tested only on inequivalent inputs. -/
def PullHom (F : Setoid X) (E : Setoid Y) (ρ : Y → ℕ → X) (H : Set Y) :=
  (∀ a ∈ H, ∀ b ∈ H, ¬ E.r a b → ¬ Comparable F (ρ a) (ρ b)) ∨
  (∀ a ∈ H, ∀ b ∈ H, ¬ E.r a b → Comparable F (ρ a) (ρ b))

theorem reduction_borel (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (E : Setoid Y) {ρ : Y → ℕ → X} (mρ : Measurable ρ)
    (red : ∀ a b, E.r a b ↔ (jump F).r (ρ a) (ρ b)) :
    MeasurableSet {p : Y × Y | E.r p.1 p.2} := by
  simp only [red]
  exact (meas_jump F mF).preimage ((mρ.comp measurable_fst).prodMk (mρ.comp measurable_snd))

variable [StandardBorelSpace Y]

/-- On the incomparable color, inclusion from the small suborder into P
already implies equivalence. The name on the suborder still takes values
in Y, even when ρ is many-to-one and its image is merely analytic. -/
theorem antichain_bound (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (bound : Supports κ F)
    (E : Setoid Y) (ρ : Y → ℕ → X) (mρ : Measurable ρ)
    (red : ∀ a b, E.r a b ↔ (jump F).r (ρ a) (ρ b))
    (anti : ∀ a b, ¬ E.r a b → ¬ Comparable F (ρ a) (ρ b)) : Supports κ E := by
  intro P _ _ t ht coh
  have inc : ∀ᶠ a in gen (P × P), Incl F (ρ (t a.fst)) (ρ (t a.snd)) :=
    coh.mono fun _ h => ((red _ _).mp h).1
  obtain ⟨M,ne,sz,ns,sub⟩ := small_inclusion mF hk bound ht mρ inc
  have eq : Eqv E (fun a : Path M => t a.up) t := by
    filter_upwards [sub] with a ha
    exact Classical.byContradiction fun h => anti _ _ h (Or.inl ha)
  exact ⟨M,inferInstance,ne.to_subtype,sz,_,ns,
    eq.stable (reduction_borel F mF E mρ red) ns,eq.flip⟩

variable [StandardBorelSpace X]

theorem chain_pinned (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (E : Setoid Y) (ρ : Y → ℕ → X) (mρ : Measurable ρ)
    (red : ∀ a b, E.r a b ↔ (jump F).r (ρ a) (ρ b))
    (chain : ∀ a b, ¬ E.r a b → Comparable F (ρ a) (ρ b)) : Pinned.{u,y} E := by
  have all (a b : Y) : Comparable F (ρ a) (ρ b) := by
    by_cases h : E.r a b
    · exact Or.inl (((red a b).mp h).1)
    · exact chain a b h
  obtain ⟨q,cq,hq⟩ := chain_countable F mF ρ mρ all
  exact roster_pin F mF E ρ mρ red q cq hq

/-- The induced partition for an arbitrary witnessing reduction.
No reduction in the other direction is needed. -/
theorem pull_bound (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) (bound : Supports κ F)
    (E : Setoid Y) (ρ : Y → ℕ → X) (mρ : Measurable ρ)
    (red : ∀ a b, E.r a b ↔ (jump F).r (ρ a) (ρ b))
    (H : Set Y) (mH : MeasurableSet H) (hom : PullHom F E ρ H) :
    Supports κ (restrictE E H) := by
  let _ : StandardBorelSpace H := mH.standardBorel
  let f := fun a : H => ρ a.val
  have mf : Measurable f := mρ.comp measurable_subtype_coe
  have eq (a b : H) : (restrictE E H).r a b ↔ (jump F).r (f a) (f b) := red a b
  rcases hom with anti | chain
  · exact antichain_bound F mF κ hk bound _ f mf eq (fun a b => anti a a.property b b.property)
  · have pin : Pinned.{u,y} (restrictE E H) :=
      chain_pinned F mF _ f mf eq (fun a b => chain a a.property b b.property)
    intro P o e t ht coh
    obtain ⟨Q,oq,nq,sz,w⟩ := (pinned_iff_supports _).mp pin P t ht coh
    exact ⟨Q,oq,nq,sz.trans hk,w⟩

theorem sharp (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) :
    Supports κ F ↔
      ∀ H : Set (ℕ → X), MeasurableSet H → Hom F H → Supports κ (restrictE (jump F) H) :=
  ⟨fun bound H mh hom => pull_bound F mF κ hk bound (jump F) id measurable_id
    (fun _ _ => Iff.rfl) H mh hom,reverse_bound F κ⟩

end
end Pins

#print axioms Pins.antichain_bound
#print axioms Pins.chain_pinned
#print axioms Pins.pull_bound
#print axioms Pins.sharp
