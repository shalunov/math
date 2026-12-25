import Virtual

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}

/-- Transfer each constituent through a product identification of jumps. -/
theorem label_transfer (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {a b : Virtual.{u,x} (jump F)} {c : Virtual.{u,x} F}
    (ab : Eqv (jump F) a.t b.t) (ac : HasLabel a c) : HasLabel b c := by
  have test (j : ℕ) : Nice (fun z : Path (b.P × c.P) => F.r (c.t z.snd) (b.t z.fst j)) :=
    name_of_measurable (c.name.snd.measurable.prodMk
      ((b.name.comp (measurable_pi_apply j)).fst.measurable)) _ mF
  refine Nice.force (Nice.ex (f := fun z : Path (b.P × c.P) => fun j =>
    F.r (c.t z.snd) (b.t z.fst j)) test) ?_
  rintro ⟨p,q⟩ g hg
  obtain ⟨r⟩ := a.ne
  obtain ⟨z,hz,ga,ba,⟨i,hi⟩⟩ := gen_exists ((p,q),r)
    ((gen_fst.eventually hg).and
      ((gen_13.eventually ab.flip).and (gen_23.eventually (gen_swap.eventually ac))))
  obtain ⟨j,hj⟩ := ba.2 i
  exact ⟨z.fst,hz.left,ga,j,F.trans hi hj⟩

/-- Densely below any condition, the chosen coordinate is itself
a stable class on a cone. No prior bound on its support is needed. -/
theorem cone_label (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (a : Virtual.{u,x} (jump F)) (p : a.P) (n : ℕ) :
    ∃ q ≤ p, ∃ c : Virtual.{u,x} F, HasLabel a c ∧
      ∀ᶠ z in gen (a.P × c.P), z.fst.Thru q → F.r (a.t z.fst n) (c.t z.snd) := by
  have hn (i : ℕ) := a.name.comp (measurable_pi_apply i)
  obtain ⟨⟨q,r⟩,le,j,hj⟩ := Nice.some_below
    (f := fun z : Path (a.P × a.P) => fun j => F.r (a.t z.fst n) (a.t z.snd j))
    (fun j => ((hn n).prod (hn j)) _ mF) (a.stable.mono fun _ h => h.1 n) (p,p)
  have hs := local_stable mF (t := fun z => a.t z n) (s := fun z => a.t z j) (hn n) q r hj
  let c : Virtual.{u,x} F := {
    P := Iic q
    ord := inferInstance
    ne := ⟨⟨q,le_rfl⟩⟩
    t := fun z => a.t z.up n
    name := (hn n).cone q
    stable := hs }
  have w : ∀ᶠ z in gen (a.P × c.P), z.fst.Thru q → F.r (a.t z.fst n) (c.t z.snd) :=
    cone_back q (((hn n).prod c.name) _ mF) hs
  exact ⟨q,le.1,c,occurs mF a.name c.name (a.stable.mono fun _ h => h.1) n q w,w⟩

theorem labels_incl (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {a b : Virtual.{u,x} (jump F)} (h : ∀ c, HasLabel a c → HasLabel b c) :
    ∀ᶠ z in gen (a.P × b.P), Incl F (a.t z.fst) (b.t z.snd) := by
  refine eventually_countable_forall.mpr ?_
  intro n
  have test (j : ℕ) : Nice (fun z : Path (a.P × b.P) => F.r (a.t z.fst n) (b.t z.snd j)) :=
    ((a.name.comp (measurable_pi_apply n)).prod
      (b.name.comp (measurable_pi_apply j))) _ mF
  refine Nice.force (Nice.ex (f := fun z : Path (a.P × b.P) => fun j =>
    F.r (a.t z.fst n) (b.t z.snd j)) test) ?_
  rintro ⟨p,r⟩ g hg
  obtain ⟨q,le,c,ac,w⟩ := cone_label mF a p n
  obtain ⟨s⟩ := c.ne
  obtain ⟨z,hz,ga,eq,⟨j,hj⟩⟩ := gen_exists ((q,r),s)
    ((gen_fst.eventually hg).and ((gen_13.eventually w).and (gen_23.eventually (h c ac))))
  exact ⟨z.fst,hz.left.weaken ⟨le,le_rfl⟩,ga,j,F.trans (eq hz.left.left) hj⟩

/-- The complete invariant of a stable virtual jump class is its set
of stable virtual constituents. -/
theorem labels_iff (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (a b : Virtual.{u,x} (jump F)) :
    Eqv (jump F) a.t b.t ↔ ∀ c, HasLabel a c ↔ HasLabel b c := by
  constructor
  · exact fun ab _ => ⟨label_transfer mF ab,label_transfer mF ab.flip⟩
  · intro h
    have l := labels_incl mF (a := a) (b := b) fun c => (h c).mp
    have r := labels_incl mF (a := b) (b := a) fun c => (h c).mpr
    exact l.and (gen_swap.eventually r)

/-- A label can be assigned a single condition and coordinate. Decide
a coordinate on a rectangle, then compare with a third generic through
its second condition so that only the first condition remains. -/
theorem label_slot (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (a : Virtual.{u,x} (jump F)) (b : Virtual.{u,x} F) (h : HasLabel a b) :
    ∃ d : a.P × ℕ, ∀ᶠ z in gen (a.P × b.P), z.fst.Thru d.1 →
      F.r (b.t z.snd) (a.t z.fst d.2) := by
  have test (j : ℕ) : Nice (fun z : Path (a.P × b.P) => F.r (b.t z.snd) (a.t z.fst j)) :=
    name_of_measurable (b.name.snd.measurable.prodMk
      ((a.name.comp (measurable_pi_apply j)).fst.measurable)) _ mF
  obtain ⟨p⟩ := a.ne
  obtain ⟨q⟩ := b.ne
  obtain ⟨⟨r,s⟩,_,n,hn⟩ := Nice.some_below
    (f := fun z : Path (a.P × b.P) => fun j => F.r (b.t z.snd) (a.t z.fst j))
    test h (p,q)
  refine ⟨(r,n),cone_back r (test n) ?_⟩
  have small : Nice (fun z : Path (Iic r × b.P) => F.r (b.t z.snd) (a.t z.fst.up n)) :=
    name_of_measurable (b.name.snd.measurable.prodMk
      (((a.name.comp (measurable_pi_apply n)).cone r).fst.measurable)) _ mF
  refine Nice.force small ?_
  intro w g hg
  obtain ⟨z,hz,ga,matchN,bb⟩ := gen_exists (w,s)
    ((gen_fst.eventually hg).and
      ((gen_13.eventually ((gen_cone_prod r).eventually hn)).and (gen_23.eventually b.stable)))
  exact ⟨z.fst,hz.left,ga,F.trans bb
    (matchN (Path.Thru.both ⟨0,(z.fst.fst.val 0).property⟩ hz.right))⟩

/-- A single condition-coordinate pair cannot serve two distinct labels.
This applies on every forcing realizing the whole family. -/
theorem label_bound (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (a : Virtual.{u,x} (jump F)) {I : Type u} (s : I → Virtual.{u,x} F)
    (sep : ∀ i j, Eqv F (s i).t (s j).t → i = j) (h : ∀ i, HasLabel a (s i)) :
    #I ≤ max ℵ₀ (#a.P) := by
  choose d hd using fun i => label_slot mF a (s i) (h i)
  have inj : Injective d := by
    intro i j e
    apply sep
    refine Nice.force (((s i).name.prod (s j).name) _ mF) ?_
    intro w g hg
    have di := hd i
    rw [e] at di
    obtain ⟨z,hz,ga,hi,hj⟩ := gen_exists (w,(d j).1)
      ((gen_fst.eventually hg).and
        ((gen_13.eventually (gen_swap.eventually di)).and
          (gen_23.eventually (gen_swap.eventually (hd j)))))
    exact ⟨z.fst,hz.left,ga,F.trans (hi hz.right) (F.symm (hj hz.right))⟩
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_prod,mk_nat,lift_aleph0,lift_uzero]
  exact (mul_le_mul' (le_max_right _ _) (le_max_left _ _)).trans_eq
    (mul_eq_self (le_max_left _ _))

end
end Pins
#print axioms Pins.cone_label
#print axioms Pins.labels_iff
#print axioms Pins.label_slot
#print axioms Pins.label_bound

namespace Pins
universe u x
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}

/-- Changing the presentation of the constituent leaves membership unchanged. -/
theorem label_congr (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (a : Virtual.{u,x} (jump F)) {b c : Virtual.{u,x} F}
    (bc : Eqv F b.t c.t) : HasLabel a b ↔ HasLabel a c := by
  have change (v w : Virtual.{u,x} F) (e : Eqv F v.t w.t) (h : HasLabel a v) : HasLabel a w := by
    have test (j : ℕ) : Nice (fun z : Path (a.P × w.P) => F.r (w.t z.snd) (a.t z.fst j)) :=
      name_of_measurable (w.name.snd.measurable.prodMk
        ((a.name.comp (measurable_pi_apply j)).fst.measurable)) _ mF
    refine Nice.force (Nice.ex (f := fun z : Path (a.P × w.P) => fun j =>
      F.r (w.t z.snd) (a.t z.fst j)) test) ?_
    intro p g hg
    obtain ⟨r⟩ := v.ne
    obtain ⟨z,hz,ga,⟨i,hi⟩,wv⟩ := gen_exists (p,r)
      ((gen_fst.eventually hg).and ((gen_13.eventually h).and (gen_23.eventually e.flip)))
    exact ⟨z.fst,hz.left,ga,i,F.trans wv hi⟩
  exact ⟨change b c bc,change c b bc.flip⟩

theorem label_nonempty (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (a : Virtual.{u,x} (jump F)) : ∃ b, HasLabel a b := by
  obtain ⟨p⟩ := a.ne
  obtain ⟨_,_,b,hb,_⟩ := cone_label mF a p 0
  exact ⟨b,hb⟩

end Pins
#print axioms Pins.label_congr
#print axioms Pins.label_nonempty
