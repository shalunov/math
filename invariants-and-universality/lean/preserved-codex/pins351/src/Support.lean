import Borel

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x y

variable {X : Type x} [MeasurableSpace X] {P Q : Type u} [Preorder P] [Preorder Q]

/-- Equivalence of the two names in the product of their actual preorders. -/
def Eqv (E : Setoid X) (t : Path P → X) (s : Path Q → X) :=
  ∀ᶠ a in gen (P × Q), E.r (t a.fst) (s a.snd)

/-- A stable virtual class has a representative on a nonempty forcing of size ≤ κ. -/
def Supports (κ : Cardinal.{u}) (E : Setoid X) :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] (t : Path P → X), Name t → Eqv E t t →
    ∃ (Q : Type u) (_ : Preorder Q) (_ : Nonempty Q), #Q ≤ κ ∧
      ∃ s : Path Q → X, Name s ∧ Eqv E s s ∧ Eqv E t s

def Pinned (E : Setoid X) :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] (t : Path P → X), Name t → Eqv E t t →
    ∃ x : X, ∀ᶠ a in gen P, E.r (t a) x

theorem Nice.force {f : Path P → Prop} (hf : Nice f)
    (h : ∀ (p : P) (g : Path P → Prop), (∀ᶠ a in gen P, g a) →
      ∃ a : Path P, a.Thru p ∧ g a ∧ f a) : ∀ᶠ a in gen P, f a := by
  obtain ⟨s,ls,hs⟩ := hf.neg
  have e : ∀ p, p ∉ s := by
    intro p hp
    obtain ⟨a,⟨n,hn⟩,ha,hf⟩ := h p _ hs
    exact ha.mpr ⟨n,ls hn hp⟩ hf
  exact hs.mono fun a ha => by
    by_contra hf
    obtain ⟨n,hn⟩ := ha.mp hf
    exact e _ hn

theorem Path.Thru.weaken {a : Path P} {p q : P} (h : a.Thru p) (hp : p ≤ q) :
    a.Thru q := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.trans hp⟩

theorem Path.Thru.left {a : Path (P × Q)} {p : P} {q : Q} (h : a.Thru (p,q)) :
    a.fst.Thru p := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.1⟩

theorem Path.Thru.right {a : Path (P × Q)} {p : P} {q : Q} (h : a.Thru (p,q)) :
    a.snd.Thru q := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.2⟩

theorem Path.Thru.both {a : Path (P × Q)} {p : P} {q : Q}
    (h : a.fst.Thru p) (k : a.snd.Thru q) : a.Thru (p,q) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  exact ⟨max n m,((a.down (le_max_left n m)).1.trans hn),
    ((a.down (le_max_right n m)).2.trans hm)⟩

omit [MeasurableSpace X] in
theorem Eqv.flip {E : Setoid X} {t : Path P → X} {s : Path Q → X}
    (h : Eqv E t s) : Eqv E s t :=
  (gen_swap.eventually h).mono fun _ e => E.symm e

theorem Eqv.stable [Nonempty Q] {E : Setoid X} (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    {t : Path P → X} {s : Path Q → X} (ht : Name t) (h : Eqv E t s) : Eqv E t t := by
  refine Nice.force ((ht.prod ht) _ mE) ?_
  rintro ⟨p,q⟩ g hg
  obtain ⟨r⟩ := ‹Nonempty Q›
  obtain ⟨a,ha,ga,hr,hs⟩ := gen_exists ((p,q),r)
    ((gen_fst.eventually hg).and ((gen_13.eventually h).and (gen_23.eventually h)))
  exact ⟨a.fst,ha.left,ga,E.trans hr (E.symm hs)⟩

end
end Pins
#print axioms Pins.Nice.force
#print axioms Pins.Eqv.stable
