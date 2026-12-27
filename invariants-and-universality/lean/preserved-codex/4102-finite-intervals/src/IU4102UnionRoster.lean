import IU4102CodedObservers
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def PairNumber (I z o k i j : V) : Prop :=
  ∃ t, val I t k ∧ val t z i ∧ val t o j

structure PairNumbering (w I z o : V) : Prop where
  decode : ∀ k, k ∈ w → ∃ i j, i ∈ w ∧ j ∈ w ∧ PairNumber I z o k i j
  encode : ∀ i j, i ∈ w → j ∈ w → ∃ k, k ∈ w ∧ PairNumber I z o k i j
  unique : ∀ k i j i' j', PairNumber I z o k i j → PairNumber I z o k i' j' → i = i' ∧ j = j'

theorem pairNumberingExists (H : ZF V) {w : V} (hw : omega w) (ad : AD w) :
    ∃ I z o, PairNumbering w I z o := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,ow,so⟩ := hw.1.2 z zw
  obtain ⟨b,bw,sb⟩ := hw.1.2 o ow
  obtain ⟨J,jg,ij⟩ := historyIndex H hw ad
  obtain ⟨I,ig,ii,oi,_⟩ := canonicalWordSlotsExists H bw (fun n => n o (succMem sb)) jg ij
  have ob := succMem sb
  have zb := (sb z).mpr (.inl (succMem so))
  refine ⟨I,z,o,?_,?_,?_⟩
  · intro k kw
    obtain ⟨t,tk⟩ := oi k kw
    have g := (typed ig tk).1
    obtain ⟨i,zi⟩ := total g zb
    obtain ⟨j,oj⟩ := total g ob
    exact ⟨i,j,(typed g zi).2,(typed g oj).2,t,tk,zi,oj⟩
  · intro i j iw jw
    obtain ⟨h,gh,eh⟩ := constantGraph (A := el o) (B := el w) H ⟨o,fun _ => Iff.rfl⟩ iw
    obtain ⟨t,ap⟩ := appendExists H h o j
    obtain ⟨k,tk⟩ := total ig (appendMaps H gh sb jw ap)
    obtain ⟨p,pp⟩ := pairExists H o j
    exact ⟨k,(typed ig tk).2,t,tk,valSub (fun v e => (ap v).mpr (.inl e))
      ((eh z i).mpr ⟨succMem so,rfl⟩),p,(ap p).mpr (.inr pp),pp⟩
  · rintro k i j i' j' ⟨t,tk,zi,oj⟩ ⟨s,sk,zi',oj'⟩
    have e := ii s t k sk tk
    subst s
    exact ⟨unique (typed ig tk).1 zi zi',unique (typed ig tk).1 oj oj'⟩

def UnionEntry (I z o x k y : V) : Prop :=
  ∃ i j t, PairNumber I z o k i j ∧ val x i t ∧ val t j y

def unionEntryF (I z o x k y : Nat) : F :=
  ex (ex (ex (both (ex (both (valF (I+4) 0 (k+4)) (both (valF 0 (z+4) 3)
    (valF 0 (o+4) 2)))) (both (valF (x+3) 2 0) (valF 0 1 (y+3))))))

theorem unionEntryS (s : Nat → V) (I z o x k y : Nat) :
    sat (unionEntryF I z o x k y) s ↔ UnionEntry (s I) (s z) (s o) (s x) (s k) (s y) := by
  simp only [unionEntryF,UnionEntry,PairNumber,exS,andS,valS,push]

def UnionRoster (w I z o x y : V) : Prop :=
  fam y (el w) ∧ ∀ k p, val y k p ↔ k ∈ w ∧ UnionEntry I z o x k p

def unionRosterF (w I z o x y : Nat) : F :=
  both (rankFamF w y) (.all (.all (iffF (valF (y+2) 1 0)
    (both (.mem 1 (w+2)) (unionEntryF (I+2) (z+2) (o+2) (x+2) 1 0)))))

theorem unionRosterS (s : Nat → V) (w I z o x y : Nat) :
    sat (unionRosterF w I z o x y) s ↔ UnionRoster (s w) (s I) (s z) (s o) (s x) (s y) := by
  simp only [unionRosterF,UnionRoster,rankFamS,sat,iffS,andS,valS,unionEntryS,push]

theorem unionRosterExists (H : ZF V) {w I z o x : V} {T : V → Prop}
    (n : PairNumbering w I z o) (gx : graph x (el w) (fun t => graph t (el w) T)) :
    ∃ y, graph y (el w) T ∧ ∀ b, UnionRoster w I z o x b ↔ b = y := by
  obtain ⟨y,gy,ey⟩ := makeGraph H (A := el w) (B := T) ⟨w,fun _ => Iff.rfl⟩
    (UnionEntry I z o x)
    (ex (both (pairF 1 2 0) (unionEntryF 3 4 5 6 2 0))) (push I (push z (push o fun _ => x)))
    (by intros; simp only [exS,andS,pairS,unionEntryS,push])
    (fun _ _ _ ⟨_,_,_,_,it,jp⟩ => (typed (typed gx it).2 jp).2)
    (by
      intro k kw
      obtain ⟨i,j,iw,jw,d⟩ := n.decode k kw
      obtain ⟨t,it⟩ := total gx iw
      obtain ⟨p,jp⟩ := total (typed gx it).2 jw
      refine ⟨p,fun u => ⟨?_,fun e => ⟨i,j,t,d,it,e.symm ▸ jp⟩⟩⟩
      rintro ⟨i',j',t',d',it',ju⟩
      obtain ⟨rfl,rfl⟩ := n.unique k i j i' j' d d'
      exact unique (typed gx it).2 ((unique gx it' it) ▸ ju) jp)
  have fy : fam y (el w) := retype gy fun _ _ _ => trivial
  exact ⟨y,gy,fun b => ⟨fun q => graphValUnique H q.1 fy fun k p =>
    (q.2 k p).trans (ey k p).symm,fun e => e.symm ▸ (show UnionRoster w I z o x y from ⟨fy,ey⟩)⟩⟩

end IU4102.Native
