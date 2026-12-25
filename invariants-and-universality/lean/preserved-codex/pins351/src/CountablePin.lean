import Support

open Set Filter Function Cardinal
namespace Pins

universe u v x
variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- When Q is countable, each dense product test yields countably many dense
    tests on P, one for every starting condition of Q. -/
theorem gen_sections [Countable Q] {f : Path P → Path Q → Prop}
    (h : ∀ᶠ a in gen (P × Q), f a.fst a.snd) :
    ∀ᶠ b in gen P, ∀ᶠ c in gen Q, f b c := by
  obtain ⟨d,hd,hf⟩ := gen_iff.mp h
  let s (i : ℕ) (q : Q) : Set P := {p | ∃ r ≤ q, (p,r) ∈ d i}
  have dense (i : ℕ) (q : Q) : DenseD (s i q) := by
    constructor
    · rintro _ _ hp ⟨r,hr,hpr⟩
      exact ⟨r,hr,(hd i).1 (show (_,r) ≤ (_,r) from ⟨hp,le_rfl⟩) hpr⟩
    · intro p
      obtain ⟨⟨p',q'⟩,le,h'⟩ := (hd i).2 (p,q)
      exact ⟨p',le.1,q',le.2,h'⟩
  have ev : ∀ᶠ b in gen P, ∀ i q, b.Hit (s i q) :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun q =>
      gen_hit (dense i q)
  filter_upwards [ev] with b hb
  let t (i : ℕ) : Set Q := {q | ∃ n, (b.val n,q) ∈ d i}
  refine gen_iff.mpr ⟨t,?_,?_⟩
  · intro i
    constructor
    · rintro q q' hq ⟨n,h'⟩
      exact ⟨n,(hd i).1 (show (b.val n,q') ≤ (b.val n,q) from ⟨le_rfl,hq⟩) h'⟩
    · intro q
      obtain ⟨n,r,hr,hpr⟩ := hb i q
      exact ⟨r,hr,n,hpr⟩
  · intro c hc
    refine hf (b.pair c) ?_
    intro i
    obtain ⟨m,n,hn⟩ := hc i
    refine ⟨max n m,(hd i).1 ?_ hn⟩
    exact ⟨b.down (le_max_left _ _),c.down (le_max_right _ _)⟩

theorem pinned_iff_supports {X : Type x} [MeasurableSpace X] (E : Setoid X) :
    Pinned.{u,x} E ↔ Supports (ℵ₀ : Cardinal.{u}) E := by
  constructor
  · intro pin P _ _ t ht eq
    obtain ⟨x,hx⟩ := pin P t ht eq
    refine ⟨ULift.{u} Unit, inferInstance, inferInstance, mk_le_aleph0,
      fun _ => x, Name.const x, Eventually.of_forall (fun _ => E.refl x), ?_⟩
    exact gen_fst.eventually hx
  · intro sup P _ _ t ht eq
    obtain ⟨Q,hQ,ne,hc,s,_,hs,ts⟩ := sup P t ht eq
    let : Countable Q := mk_le_aleph0_iff.mp hc
    have ev : ∀ᶠ b in gen Q, ∀ᶠ c in gen Q, E.r (s b) (s c) :=
      gen_sections (f := fun b c => E.r (s b) (s c)) hs
    obtain ⟨a,ha⟩ := ev.exists
    refine ⟨s a,?_⟩
    filter_upwards [gen_sections (f := fun b c => E.r (t b) (s c)) ts] with b hb
    obtain ⟨c,hbc,hac⟩ := (hb.and ha).exists
    exact E.trans hbc (E.symm hac)

end Pins
#print axioms Pins.gen_sections
#print axioms Pins.pinned_iff_supports
