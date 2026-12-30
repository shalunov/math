import IU13BMountClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q P H J D E K U V n i s t A B : M.obj}

/-- Only one-coordinate witnesses from the target's least family.
No ambient truth predicate and no external formula enumeration. -/
def Witnesses (M : ZFCModel.{0}) (P H : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ V, codes M n P V → ∀ E,
    (∀ K, Closed M n P P V V K → M.atPair K E E) →
    ∀ i, M.mem i n → ∀ s, M.Map s n H →
      (∃ t, M.mem t E ∧ column M n P s t i) →
        ∃ t, M.mem t E ∧ column M n P s t i ∧ M.mem (M.app t i) H

def Sync (M : ZFCModel.{0}) (n J s t : M.obj) :=
  ∀ i, M.mem i n → M.app t i = M.app J (M.app s i)

def Matched (M : ZFCModel.{0}) (n J U V D E : M.obj) :=
  M.sub D U ∧ M.sub E V ∧ ∀ s t, M.mem s U → M.mem t V → Sync M n J s t →
    (M.mem s D ↔ M.mem t E)

theorem matching_graph (m : M.Map J Q P) (u : codes M n Q U) (v : codes M n P V)
    (K : M.obj) :
    ∃ L, ∀ D E, M.atPair L D E ↔ M.atPair K E E ∧ Matched M n J U V D E := by
  obtain ⟨L,l⟩ := M.relate (M.power U) (M.power V)
    (push K (push U (push V (push n (M.env J)))))
    (fun z => M.atPair (z 2) (z 1) (z 1) ∧
      ∀ s t, M.mem s (z 3) → M.mem t (z 4) →
        (∀ i x y, M.mem i (z 5) → M.atPair s i x → M.atPair t i y → M.atPair (z 6) x y) →
        (M.mem s (z 0) ↔ M.mem t (z 1))) (by sets16410)
  change M.Rel (M.power U) (M.power V) L (fun D E => M.atPair K E E ∧
    ∀ s t, M.mem s U → M.mem t V →
      (∀ i x y, M.mem i n → M.atPair s i x → M.atPair t i y → M.atPair J x y) →
      (M.mem s D ↔ M.mem t E)) at l
  refine ⟨L,fun D E => ?_⟩
  have read a b (au : M.mem a U) (bv : M.mem b V) :
      (∀ i x y, M.mem i n → M.atPair a i x → M.atPair b i y → M.atPair J x y) ↔ Sync M n J a b := by
    have x := (u a).mp au
    have y := (v b).mp bv
    constructor
    · exact fun k i ni => (map_at m (k i _ _ ni (x.2 _ ni).2 (y.2 _ ni).2)).symm
    intro k i c d ni ac bd
    rw [←map_at x ac,←map_at y bd,k i ni]
    exact (m.2 _ (x.2 _ ni).1).2
  constructor
  · intro p
    obtain ⟨a,b,d,e,z⟩ := l.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) z
    obtain ⟨k,f⟩ := (l.2 _ _ d e).mp p
    exact ⟨k,(M.laws.power_spec _ _).mp d,(M.laws.power_spec _ _).mp e,
      fun _ _ x y h => f _ _ x y ((read _ _ x y).mpr h)⟩
  rintro ⟨k,d,e,f⟩
  exact (l.2 _ _ ((M.laws.power_spec _ _).mpr d) ((M.laws.power_spec _ _).mpr e)).mpr
    ⟨k,fun _ _ x y h => f _ _ x y ((read _ _ x y).mp h)⟩

theorem Matched.project (h : Matched M n J U V D E)
    (m : M.Map J Q P) (r : RangeOf M J Q H) (u : codes M n Q U) (v : codes M n P V)
    (w : Witnesses M P H) (nw : M.mem n M.omega) (ni : M.mem i n)
    (k : ∀ K, Closed M n P P V V K → M.atPair K E E)
    (a : Large.project M n Q D i A) (b : Large.project M n P E i B) :
    Matched M n J U V A B := by
  have du := h.1
  have ev' := h.2.1
  refine ⟨fun s sa => (u s).mpr (by obtain ⟨_,_,c,_⟩ := (a _).mp sa;exact c),
    fun t tb => (v t).mpr (by obtain ⟨_,_,c,_⟩ := (b _).mp tb;exact c),?_⟩
  intro s t su tv fit
  have x := (u s).mp su
  have y := (v t).mp tv
  rw [a,b]
  constructor
  · rintro ⟨p,pd,_,pm,col⟩
    obtain ⟨z,zm,e,f⟩ := change_at (a := i) y (m.2 _ (pm.2 _ ni).1).1
    refine ⟨z,(h.2.2 p z (du _ pd) ((v _).mpr zm) ?_).mp pd,y,zm,e⟩
    intro j jn
    by_cases eq : j = i
    · subst j
      exact f ni
    rw [←e _ jn eq,fit _ jn,col _ jn eq]
  intro hit
  have th : M.Map t n H := ⟨y.1,fun j jn =>
    ⟨(r _).mpr ⟨_,(x.2 _ jn).1,(fit _ jn).symm⟩,(y.2 _ jn).2⟩⟩
  obtain ⟨z,ze,⟨_,zm,col⟩,e⟩ := w _ nw _ v _ k _ ni t th hit
  obtain ⟨p,pq,eq⟩ := (r _).mp e
  obtain ⟨g,gm,off,atI⟩ := change_at (a := i) x pq
  refine ⟨g,(h.2.2 g z ((u _).mpr gm) (ev' _ ze) ?_).mpr ze,x,gm,off⟩
  intro j jn
  by_cases q : j = i
  · subst j
    rw [atI ni,eq]
  rw [←col _ jn q,fit _ jn,off _ jn q]
end IU13B1.Neeman
