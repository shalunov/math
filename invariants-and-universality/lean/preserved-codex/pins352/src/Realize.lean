import Global
import CollapseFamily

open Set Filter Function Cardinal
open scoped Classical

namespace Pins
noncomputable section
universe u x
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}
variable {I : Type u} [Nonempty I] (s : I → Virtual.{u,x} F)
namespace Family
open Stage

variable (d : ∀ i, (s i).P)

abbrev Forcing := Stage (Q := fun i => (s i).P) d

def entry (i : I) (a : Path (Forcing s d)) :=
  (s i).t (proj i a)

def listing (a : Path (Forcing s d)) (n : ℕ) : X :=
  entry s d ((slot d n).read a) a

theorem listing_name : Name (listing s d) := by
  apply name_of_measurable
  apply measurable_pi_iff.mpr
  intro n
  exact ((slot d n).mix_name (entry s d) (fun i => proj_name (s i).name)).measurable

/-- For a fixed index, the independent product reads agree on its class.
Mix by the index decided in the nth slot, then intersect over n. -/
theorem listing_incl :
    ∀ᶠ a in gen (Forcing s d × Forcing s d), Incl F (listing s d a.fst) (listing s d a.snd) := by
  refine eventually_countable_forall.mpr ?_
  intro n
  let hit (i : I) (a : Path (Forcing s d × Forcing s d)) :=
    ∃ j, F.r (entry s d i a.fst) (listing s d a.snd j)
  refine (slot d n).mix_fst (f := hit) ?_
  intro i
  filter_upwards [(proj_pair (d := d) i).eventually (s i).stable,gen_snd.eventually (covers d i)]
    with a h c
  obtain ⟨j,he⟩ := c
  refine ⟨j,?_⟩
  unfold listing
  rw [he]
  exact h

def full : Virtual.{u,x} (jump F) where
  P := Forcing s d
  t := listing s d
  name := listing_name s d
  stable := (listing_incl s d).and (gen_swap.eventually (listing_incl s d))

theorem label_iff (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (b : Virtual.{u,x} F) :
    HasLabel (full s d) b ↔ ∃ i, Eqv F (s i).t b.t := by
  change (∀ᶠ a in gen (Forcing s d × b.P), ∃ j, F.r (b.t a.snd) (listing s d a.fst j)) ↔ _
  constructor
  · intro h
    by_contra hn
    have bad (j : ℕ) : ∀ᶠ a in gen (Forcing s d × b.P), ¬ F.r (b.t a.snd) (listing s d a.fst j) := by
      refine (slot d j).mix_fst
        (f := fun i (a : Path (Forcing s d × b.P)) => ¬ F.r (b.t a.snd) (entry s d i a.fst)) ?_
      intro i
      have he : ¬ Eqv F (s i).t b.t := fun hi => hn ⟨i,hi⟩
      exact ((proj_left (d := d) i).eventually
        (virtual_disjoint (a := s i) (b := b) mF he)).mono fun _ e h' => e (F.symm h')
    obtain ⟨a,⟨j,hj⟩,ha⟩ := (h.and (eventually_countable_forall.mpr bad)).exists
    exact ha j hj
  · rintro ⟨i,hi⟩
    filter_upwards [(proj_left (d := d) i).eventually hi,gen_fst.eventually (covers d i)]
      with a h c
    obtain ⟨j,he⟩ := c
    refine ⟨j,?_⟩
    unfold listing
    rw [he]
    exact F.symm h

end Family

/-- Every nonempty family of at most μ virtual classes with representatives
of size at most μ occurs as exactly the constituents of one jump name of
size at most μ. Repeated equivalent indices are allowed. -/
theorem realize_family (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {I : Type u} [Nonempty I] (s : I → Virtual.{u,x} F)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hi : #I ≤ μ) (hs : ∀ i, #(s i).P ≤ μ) :
    ∃ a : Virtual.{u,x} (jump F), #a.P ≤ μ ∧
      ∀ b : Virtual.{u,x} F, HasLabel a b ↔ ∃ i, Eqv F (s i).t b.t := by
  let d : ∀ i, (s i).P := fun i => Classical.choice (s i).ne
  exact ⟨Family.full s d,Family.Stage.size (d := d) hμ hi hs,Family.label_iff s d mF⟩

end
end Pins

#print axioms Pins.Family.listing_name
#print axioms Pins.Family.listing_incl
#print axioms Pins.Family.label_iff
#print axioms Pins.realize_family
