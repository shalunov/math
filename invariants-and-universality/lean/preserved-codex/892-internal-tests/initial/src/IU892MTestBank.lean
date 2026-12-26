import IU892MTestPredicates

/-! Replacement of each value in an arbitrary internal bank by its exact
nonmeager acceptance set. The result is one internal bank with the same
budgets, levels, list lengths and individual positions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {A B s l l' f g g' z t u E U H c w d x a a' : M}

theorem ZF.test_section (Z : ZF M) (z t u E x U : M) :
    ∃ b, TestSection b z t u E x U :=
  Z.cut U (fun e => AcceptedPair (e (param z)) (e (param t)) (e (param u))
    (e (param E)) (e (param x)) (e arg)) (by apply D.AcceptedPair)

theorem NonmeagerTest.read (Z : ZF M) (h : TestSection a z t u E x U) :
    NonmeagerTest z t u E x U c w ↔ ¬ MeagerIn a c w := by
  constructor
  · rintro ⟨b,hb,hn⟩
    have e : b = a := Z.ext fun y => (hb y).trans (h y).symm
    exact e ▸ hn
  · exact fun hn => ⟨a,h,hn⟩

theorem ZF.acceptance (Z : ZF M) (z t u E U H c w : M) :
    ∃ a, AcceptanceSet a z t u E U H c w :=
  Z.cut H (fun e => NonmeagerTest (e (param z)) (e (param t)) (e (param u))
    (e (param E)) (e arg) (e (param U)) (e (param c)) (e (param w))) (by apply D.NonmeagerTest)

theorem AcceptanceSet.unique (Z : ZF M) (h : AcceptanceSet a z t u E U H c w)
    (h' : AcceptanceSet a' z t u E U H c w) : a = a' :=
  Z.ext fun x => (h x).trans (h' x).symm

theorem ReadList.unique (Z : ZF M) (h : ReadList s l z t u U H c w)
    (h' : ReadList s l' z t u U H c w) : l = l' := by
  obtain ⟨d,_,_,hs,hl,he⟩ := h
  obtain ⟨d',_,_,hs',hl',he'⟩ := h'
  have e := hs.dom_eq Z hs'
  subst d'
  apply Z.mapExt hl hl'
  intro i hi a b ha hb
  obtain ⟨E,hE⟩ := hs.2.1 i hi
  exact (he i E a hE ha).unique Z (he' i E b hE hb)

theorem ReadLevels.unique (Z : ZF M) (hf : Graph f w)
    (h : ReadLevels f g z t u U H c w) (h' : ReadLevels f g' z t u U H c w) : g = g' := by
  apply Z.mapExt h.1 h'.1
  intro k hk l l' hl hl'
  obtain ⟨s,hs⟩ := hf.2.1 k hk
  exact (h.2 k s l hs hl).unique Z (h'.2 k s l' hs hl')

theorem ZF.read_list (Z : ZF M) (z t u U H c : M) (hd : d ∈ₘ w)
    (hp : Positive d) (hs : Graph s d) : ∃ l, ReadList s l z t u U H c w := by
  obtain ⟨v,hv⟩ := Z.power H
  obtain ⟨l,hl,he⟩ := Z.makeMap d v (fun e =>
      ∃ E, Get (e (par s)) (e fstV) E ∧ AcceptanceSet (e sndV)
        (e (par z)) (e (par t)) (e (par u)) E (e (par U)) (e (par H)) (e (par c)) (e (par w)))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.AcceptanceSet)
    (by
      intro i hi
      obtain ⟨E,hE⟩ := hs.2.1 i hi
      obtain ⟨a,ha⟩ := Z.acceptance z t u E U H c w
      refine ⟨a,⟨(hv a).mpr (fun _ h => ((ha _).mp h).1),E,hE,ha⟩,?_⟩
      rintro b ⟨_,E',hE',hb⟩
      have eq : E' = E := hs.2.2 _ _ _ hE' hE
      subst E'
      exact AcceptanceSet.unique Z hb ha)
  refine ⟨l,d,hd,hp,hs,hl.1,fun i E a hE ha => ?_⟩
  obtain ⟨E',hE',h⟩ := he i a ha
  have eq : E' = E := hs.2.2 _ _ _ hE' hE
  subst E'
  exact h

theorem ZF.list_space (Z : ZF M) (hw : Omega w) (H : M) :
    ∃ v, ∀ s l z t u U c, ReadList s l z t u U H c w → l ∈ₘ v := by
  obtain ⟨p,hp⟩ := Z.power H
  obtain ⟨b,hb⟩ := Z.product w p
  obtain ⟨v,hv⟩ := Z.power b
  refine ⟨v,?_⟩
  rintro s l z t u U c ⟨d,hd,_,hs,hl,he⟩
  apply (hv l).mpr
  intro r hr
  obtain ⟨i,a,hi,hop⟩ := hl.1 r hr
  obtain ⟨E,hE⟩ := hs.2.1 i hi
  have h := he i E a hE ⟨r,hop,hr⟩
  exact hb.get (hw.closed Z hd _ hi) ((hp a).mpr (fun x hx => ((h x).mp hx).1)) hop

theorem ZF.read_levels (Z : ZF M) (hw : Omega w) (z t u U H c : M) (hf : Graph f w)
    (hlists : ∀ k s, Get f k s → ∃ d, d ∈ₘ w ∧ Positive d ∧ Graph s d) :
    ∃ g, ReadLevels f g z t u U H c w := by
  obtain ⟨v,hv⟩ := Z.list_space hw H
  obtain ⟨g,hg,he⟩ := Z.makeMap w v (fun e =>
      ∃ s, Get (e (par f)) (e fstV) s ∧ ReadList s (e sndV)
        (e (par z)) (e (par t)) (e (par u)) (e (par U)) (e (par H)) (e (par c)) (e (par w)))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.ReadList)
    (by
      intro k hk
      obtain ⟨s,hs⟩ := hf.2.1 k hk
      obtain ⟨d,hd,hp,hm⟩ := hlists k s hs
      obtain ⟨l,hl⟩ := Z.read_list z t u U H c hd hp hm
      refine ⟨l,⟨hv _ _ _ _ _ _ _ hl,s,hs,hl⟩,?_⟩
      rintro l' ⟨_,s',hs',hl'⟩
      have eq : s' = s := hf.2.2 _ _ _ hs' hs
      subst s'
      exact ReadList.unique Z hl' hl)
  refine ⟨g,hg.1,fun k s l hs hl => ?_⟩
  obtain ⟨s',hs',h⟩ := he k l hl
  have eq : s' = s := hf.2.2 _ _ _ hs' hs
  subst s'
  exact h

theorem ZF.level_space (Z : ZF M) (hw : Omega w) (H : M) :
    ∃ v, ∀ f g z t u U c, Graph f w → ReadLevels f g z t u U H c w → g ∈ₘ v := by
  obtain ⟨p,hp⟩ := Z.list_space hw H
  obtain ⟨b,hb⟩ := Z.product w p
  obtain ⟨v,hv⟩ := Z.power b
  refine ⟨v,?_⟩
  rintro f g z t u U c hf ⟨hg,he⟩
  apply (hv g).mpr
  intro r hr
  obtain ⟨i,l,hi,hop⟩ := hg.1 r hr
  obtain ⟨s,hs⟩ := hf.2.1 i hi
  exact hb.get hi (hp _ _ _ _ _ _ _ (he i s l hs ⟨r,hop,hr⟩)) hop

theorem read_bank (Z : ZF M) (hw : Omega w) (hA : BankAt A w) (z t u U H c : M) :
    ∃ B, BankAt B w ∧ ReadBank A B z t u U H c w := by
  obtain ⟨v,hv⟩ := Z.level_space hw H
  obtain ⟨B,hB,he⟩ := Z.makeMap w v (fun e =>
      ∃ f, Get (e (par A)) (e fstV) f ∧ ReadLevels f (e sndV)
        (e (par z)) (e (par t)) (e (par u)) (e (par U)) (e (par H)) (e (par c)) (e (par w)))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.ReadLevels)
    (by
      intro j hj
      obtain ⟨f,hf⟩ := hA.1.2.1 j hj
      have hf' := hA.2.1 j f hf
      obtain ⟨g,hg⟩ := Z.read_levels hw z t u U H c hf'
        (fun k s hs => hA.2.2 j k s ⟨f,hf,hs⟩)
      refine ⟨g,⟨hv _ _ _ _ _ _ _ hf' hg,f,hf,hg⟩,?_⟩
      rintro g' ⟨_,f',hf'',hg'⟩
      have eq : f' = f := hA.1.2.2 _ _ _ hf'' hf
      subst f'
      exact ReadLevels.unique Z hf' hg' hg)
  have read (j f g : M) (hf : Get A j f) (hg : Get B j g) :
      ReadLevels f g z t u U H c w := by
    obtain ⟨f',hf',h⟩ := he j g hg
    have eq : f' = f := hA.1.2.2 _ _ _ hf' hf
    subst f'
    exact h
  refine ⟨B,⟨hB.1,?_,?_⟩,hB.1,read⟩
  · intro j g hg
    obtain ⟨f,hf⟩ := hA.1.2.1 j (hB.1.domain hg)
    exact (read j f g hf hg).1
  · rintro j k l ⟨g,hg,hl⟩
    obtain ⟨f,hf⟩ := hA.1.2.1 j (hB.1.domain hg)
    have hread := read j f g hf hg
    obtain ⟨s,hs⟩ := (hA.2.1 j f hf).2.1 k (hread.1.domain hl)
    obtain ⟨d,hd,hp,_,hm,_⟩ := hread.2 k s l hs hl
    exact ⟨d,hd,hp,hm⟩

#check read_bank
#print axioms read_bank
end IU.SmallTests
