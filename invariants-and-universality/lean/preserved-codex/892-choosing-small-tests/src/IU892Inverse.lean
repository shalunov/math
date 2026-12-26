import IU892NullUnion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d f a b v x y : X}

def Pre (f a b : X) := ∀ x, x ∈ₘ b ↔ ∃ y, Get f x y ∧ y ∈ₘ a

theorem preD {α : Type*} (f a b : α) : D fun e : α → X => Pre (e f) (e a) (e b) := by
  unfold Pre
  apply D.all; apply D.iff; apply D.atom; apply D.ex; apply D.conj; apply D.Get; apply D.atom

theorem Pre.eval (h : Pre f a b) (hf : MapTo f d c) (e : Get f x y) :
    x ∈ₘ b ↔ y ∈ₘ a := by
  refine (h x).trans ⟨?_,fun t => ⟨y,e,t⟩⟩
  rintro ⟨z,g,t⟩
  exact hf.single g e ▸ t

theorem Pre.sub (h : Pre f a b) (hf : Graph f d) : Sub b d := by
  intro x hx
  obtain ⟨_,e,_⟩ := (h x).mp hx
  exact hf.domain e

theorem Pre.ext (Z : ZF X) (h : Pre f a b) (h' : Pre f a v) : b = v :=
  Z.ext fun x => (h x).trans (h' x).symm

theorem pre_exists (Z : ZF X) (hf : Graph f d) (a : X) : ∃ b, Pre f a b := by
  obtain ⟨b,hb⟩ := Z.cut d (fun e => ∃ y, Get (e (param f)) (e arg) y ∧ y ∈ₘ e (param a))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.atom)
  refine ⟨b,fun x => (hb x).trans ⟨And.right,?_⟩⟩
  rintro ⟨y,g,t⟩
  exact ⟨hf.domain g,y,g,t⟩

theorem pull_sequence {g u : X} (Z : ZF X) (hf : MapTo f d c)
    (hg : Graph g w) (hu : SeqUnion u g w) (hp : Pre f u b) :
    ∃ h, Graph h w ∧ SeqUnion b h w ∧
      ∀ i t, Get h i t → ∃ s, Get g i s ∧ Pre f s t := by
  obtain ⟨D',hD⟩ := Z.power d
  obtain ⟨h,hh,e⟩ := Z.makeMap w D' (fun v =>
    ∃ s, Get (v (par g)) (v fstV) s ∧ Pre (v (par f)) s (v sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply preD) (by
      intro i hi
      obtain ⟨s,r⟩ := hg.2.1 _ hi
      obtain ⟨t,p⟩ := pre_exists Z hf.1 s
      refine ⟨t,⟨(hD _).mpr (p.sub hf.1),s,r,p⟩,?_⟩
      rintro v ⟨_,s',g',v'⟩
      obtain rfl := hg.2.2 _ _ _ g' r
      exact Pre.ext Z v' p)
  change ∀ i t, Get h i t → ∃ s, Get g i s ∧ Pre f s t at e
  refine ⟨h,hh.1,fun x => (hp x).trans ?_,e⟩
  constructor
  · rintro ⟨y,g',hy⟩
    obtain ⟨i,s,hi,gs,hs⟩ := (hu y).mp hy
    obtain ⟨t,r⟩ := hh.total hi
    obtain ⟨s',gs',p⟩ := e _ _ r
    obtain rfl := hg.2.2 _ _ _ gs' gs
    exact ⟨i,t,hi,r,(p.eval hf g').mpr hs⟩
  · rintro ⟨i,t,hi,r,ht⟩
    obtain ⟨s,g',p⟩ := e _ _ r
    obtain ⟨y,q,hs⟩ := (p x).mp ht
    exact ⟨y,q,(hu y).mpr ⟨i,s,hi,g',hs⟩⟩

def ReadsWords (f c w : X) := ∀ s a b, Word s w → Cylinder a s c → Pre f a b → BorelSet b c w

/-- The class of sets with Borel pullback is an actual internal
sigma algebra, including the internal sequences of arbitrary length. -/
theorem pull_borel (Z : ZF X) (hf : MapTo f d c) (hd : BorelSet d c w)
    (h : ReadsWords f c w) (ha : BorelSet a c w) (hp : Pre f a b) :
    BorelSet b c w := by
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨S,H⟩ := Z.cut s (fun e => ∀ v, Pre (e (param f)) (e arg) v →
      BorelSet v (e (param c)) (e (param w)))
    (by apply D.all; apply D.imp; apply preD; apply D.BorelSet)
  change ∀ a, a ∈ₘ S ↔ a ∈ₘ s ∧ ∀ v, Pre f a v → BorelSet v c w at H
  have sub (u : X) (hu : u ∈ₘ S) : Sub u c := (hs u).mp ((H u).mp hu).1
  suffices σ : BaseSigma S c w from ((H _).mp (ha.2 S σ)).2 _ hp
  refine ⟨⟨sub,(H c).mpr ⟨(hs _).mpr (BM.sub_refl _),?_⟩,?_,?_,?_⟩,?_⟩
  · intro v p
    have eq : v = d := Pre.ext Z p (fun x =>
      ⟨fun hx => by obtain ⟨y,t⟩ := hf.total hx; exact ⟨_,t,hf.range t⟩,
       by rintro ⟨_,t,_⟩; exact hf.1.domain t⟩)
    exact eq.symm ▸ hd
  · intro u r hu hr
    refine (H r).mpr ⟨(hs _).mpr fun x hx => ((hr x).mp hx).1,fun v p => ?_⟩
    obtain ⟨t,q⟩ := pre_exists Z hf.1 u
    refine hd.relative_diff Z (((H u).mp hu).2 _ q) (fun x => ?_)
    by_cases hx : x ∈ₘ d
    · obtain ⟨y,g⟩ := hf.total hx
      rw [p.eval hf g,hr y,q.eval hf g,and_iff_right hx,and_iff_right (hf.range g)]
    · exact iff_of_false (fun t => hx (p.sub hf.1 _ t)) (fun t => hx t.1)
  · intro u r l hu hr hl
    refine (H l).mpr ⟨(hs _).mpr fun x hx => ((hl x).mp hx).elim (sub _ hu x) (sub _ hr x),
      fun v p => ?_⟩
    obtain ⟨t,q⟩ := pre_exists Z hf.1 u
    obtain ⟨z,k⟩ := pre_exists Z hf.1 r
    refine BorelSet.join (fun x => ?_) (((H u).mp hu).2 _ q) (((H r).mp hr).2 _ k)
    by_cases hx : x ∈ₘ d
    · obtain ⟨y,g⟩ := hf.total hx
      rw [p.eval hf g,hl y,q.eval hf g,k.eval hf g]
    · exact iff_of_false (fun e => hx (p.sub hf.1 _ e))
        (fun e => hx (e.elim (q.sub hf.1 x) (k.sub hf.1 x)))
  · intro g u hg hu
    refine (H u).mpr ⟨(hs _).mpr ?_,fun v p => ?_⟩
    · intro x hx
      obtain ⟨_,_,_,e,r⟩ := (hu x).mp hx
      exact sub _ (hg.range e) _ r
    · obtain ⟨k,hk,hr,r⟩ := pull_sequence Z hf hg.1 hu p
      refine BorelSet.seq hr hk fun i t e => ?_
      obtain ⟨_,g',q⟩ := r _ _ e
      exact ((H _).mp (hg.range g')).2 _ q
  · exact fun u t ht r => (H _).mpr
      ⟨(hs _).mpr fun x hx => ((r x).mp hx).1,fun v => h t u v ht r⟩

#print axioms pull_borel
end IU892Transfer
