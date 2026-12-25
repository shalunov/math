import Constituents
open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x
variable {P Q : Type u} [Preorder P] [Preorder Q]
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}

/-- A constituent identified below q occurs in the full enumeration, with
the coordinate allowed to depend on the product generic. -/
theorem occurs (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {t : Path P → ℕ → X} (ht : Name t) {s : Path Q → X} (hs : Name s)
    (h : ∀ᶠ a in gen (P × P), ∀ n, ∃ j, F.r (t a.fst n) (t a.snd j))
    (n : ℕ) (q : P)
    (w : ∀ᶠ a in gen (P × Q), a.fst.Thru q → F.r (t a.fst n) (s a.snd)) :
    ∀ᶠ a in gen (P × Q), ∃ j, F.r (s a.snd) (t a.fst j) := by
  have test (j : ℕ) : Nice (fun a : Path (P × Q) => F.r (s a.snd) (t a.fst j)) := by
    exact name_of_measurable (hs.snd.measurable.prodMk
      ((ht.comp (measurable_pi_apply j)).fst.measurable)) _ mF
  refine Nice.force (Nice.ex (f := fun a : Path (P × Q) => fun j =>
    F.r (s a.snd) (t a.fst j)) test) ?_
  rintro ⟨p,r⟩ g hg
  obtain ⟨a,ha,ga,coh,eq⟩ := gen_exists ((p,r),q)
    ((gen_fst.eventually hg).and
      ((gen_13.eventually (gen_swap.eventually h)).and
        (gen_23.eventually (gen_swap.eventually w))))
  obtain ⟨j,hj⟩ := coh n
  exact ⟨a.fst,ha.left,ga,j,F.trans (F.symm (eq ha.right)) hj⟩

/- A common comparison name transfers membership to a pair of
independent reads. The middle name is quantified away using density. -/
omit [MeasurableSpace X] in
theorem share {M : Set P} [Nonempty Q] (t : Path P → ℕ → X) (s : Path Q → X)
    (n : ℕ) (q : M) (r : P)
    (w : ∀ᶠ a in gen (M × Q), a.fst.up.Thru q.val → F.r (t a.fst.up n) (s a.snd))
    (h : ∀ᶠ a in gen (P × Q), ∃ j, F.r (s a.snd) (t a.fst j))
    (g : Path (M × P) → Prop) (hg : ∀ᶠ a in gen (M × P), g a) :
    ∃ a : Path (M × P), a.Thru (q,r) ∧ g a ∧ ∃ j, F.r (t a.fst.up n) (t a.snd j) := by
  obtain ⟨b⟩ := ‹Nonempty Q›
  obtain ⟨a,ha,ga,eq,⟨j,hj⟩⟩ := gen_exists ((q,r),b)
    ((gen_fst.eventually hg).and ((gen_13.eventually w).and (gen_23.eventually h)))
  obtain ⟨k,hk⟩ := ha.left.left
  exact ⟨a.fst,ha.left,ga,j,F.trans (eq ⟨k,hk⟩) hj⟩
end
end Pins
#print axioms Pins.occurs
#print axioms Pins.share
