import Support

open Set Filter Function
namespace Pins

universe u x y

/-- A Borel test that agrees on the two independent evaluations has a ground truth value. -/
theorem Nice.ground {P : Type u} [Preorder P] {f : Path P → Prop} (hf : Nice f)
    (inv : ∀ᶠ a in gen (P × P), f a.fst → f a.snd) :
    ∃ b : Prop, ∀ᶠ a in gen P, f a ↔ b := by
  obtain ⟨s,ls,hs⟩ := hf
  rcases s.eq_empty_or_nonempty with h|⟨p,hp⟩
  · refine ⟨False,hs.mono ?_⟩
    intro a ha
    simpa only [h,Path.Hit,notMem_empty,exists_false] using ha
  · have all : ∀ᶠ a in gen P, f a := by
      refine Nice.force ⟨s,ls,hs⟩ ?_
      intro q g hg
      obtain ⟨a,ha,hf',hg',hi⟩ := gen_exists (p,q)
        ((gen_fst.eventually hs).and ((gen_snd.eventually hg).and inv))
      obtain ⟨n,hn⟩ := ha.left
      exact ⟨a.snd,ha.right,hg',hi (hf'.mpr ⟨n,ls hn hp⟩)⟩
    exact ⟨True,all.mono fun _ h => iff_true_intro h⟩

/-- A subfamily of the jump covered by countably many F-classes is pinned.
    The countable set q need only meet those classes. -/
theorem roster_pin {X : Type x} {Y : Type y} [MeasurableSpace X] [MeasurableSpace Y]
    (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (E : Setoid Y) (f : Y → ℕ → X) (mf : Measurable f)
    (red : ∀ a b, E.r a b ↔ (∀ i, ∃ j, F.r (f a i) (f b j)) ∧
      (∀ i, ∃ j, F.r (f b i) (f a j)))
    (q : Set X) (cq : q.Countable) (cover : ∀ a : Y, ∀ n, ∃ x ∈ q, F.r (f a n) x) :
    Pinned.{u,y} E := by
  intro P _ _ t ht coh
  let test (x : q) (a : Path P) := ∃ i, F.r (f (t a) i) x.val
  have read (x : q) : Nice (test x) := by
    refine Nice.ex (f := fun a i => F.r (f (t a) i) x.val) ?_
    intro i
    have mi : Measurable (fun a => f (t a) i) :=
      (measurable_pi_apply i).comp (mf.comp ht.measurable)
    exact mF.preimage (mi.prodMk (measurable_const (a := x.val)))
  have inv (x : q) : ∀ᶠ a in gen (P × P), test x a.fst → test x a.snd := by
    filter_upwards [coh] with a ha
    rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := ((red _ _).mp ha).1 i
    exact ⟨j,F.trans (F.symm hj) hi⟩
  choose b hb using fun x => (read x).ground (inv x)
  let : Countable q := cq.to_subtype
  have joint : ∀ᶠ a in gen P, ∀ x, test x a ↔ b x := eventually_countable_forall.mpr hb
  have hit (a c : Path P) (ha : ∀ x, test x a ↔ b x) (hc : ∀ x, test x c ↔ b x)
      (i : ℕ) : ∃ j, F.r (f (t a) i) (f (t c) j) := by
    obtain ⟨x,hx,hix⟩ := cover (t a) i
    obtain ⟨j,hjx⟩ := (hc ⟨x,hx⟩).mpr ((ha ⟨x,hx⟩).mp ⟨i,hix⟩)
    exact ⟨j,F.trans hix (F.symm hjx)⟩
  obtain ⟨c,hc⟩ := joint.exists
  exact ⟨t c,joint.mono fun a ha => (red _ _).mpr ⟨hit a c ha hc,hit c a hc ha⟩⟩

end Pins
#print axioms Pins.Nice.ground
#print axioms Pins.roster_pin
