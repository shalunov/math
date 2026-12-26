import Union621
import Flips621

open IU16410
namespace IU621
universe u

def AllPerfect (M : Sets.{u}) (k E p : M.obj) : Prop :=
  ∀ P, Perfect M P → ∀ dP, Tagged M k E P dP → TaggedBij M dP p

def QSum (M : Sets.{u}) (q k E S d p : M.obj) : Prop :=
  (Classifiable M k E ↔ ¬ M.AtMost q S) ∧
  (Classifiable M k E ↔ Selection M S) ∧
  (Classifiable M k E ↔ AllPerfect M k E p) ∧
  (Classifiable M k E ↔ M.AtMost d p) ∧
  (Classifiable M k E → Orders M S) ∧
  (¬ Classifiable M k E →
    ∃ i r, M.mem i k ∧ Row M E i r ∧ ¬ M.AtMost r (Cantor M) ∧ M.AtMost q r)

variable {M : Sets.{u}} {q k E S d p P K dP dK a b c : M.obj}

theorem ZF.inputs (h : ZF M) (k E : M.obj) :
    ∃ q S d p, QuotientZero M q ∧ Family M k E S ∧ Tagged M k E (Cantor M) d ∧
      Product M k (Cantor M) p ∧ ∀ P, ∃ dP, Tagged M k E P dP := by
  obtain ⟨q,hq⟩ := h.zeroQuotient
  obtain ⟨S,hs⟩ := h.family k E
  obtain ⟨d,hd⟩ := h.tagged k E (Cantor M)
  obtain ⟨p,hp⟩ := h.product k (Cantor M)
  exact ⟨q,S,d,p,hq,hs,hd,hp,h.tagged k E⟩

theorem ZF.emptyTest (h : ZF M) (hd : Tagged M k E M.empty d) : d = M.empty := by
  apply h.ext
  intro t
  refine ⟨fun ht => ?_,fun ht => (h.empty _ ht).elim⟩
  obtain ⟨_,_,_,_,⟨x,_,hx⟩,_⟩ := (hd t).mp ht
  exact (h.empty x hx).elim

theorem ZF.noRows (h : ZF M) (hs : Family M M.empty E S)
    (hd : Tagged M M.empty E P d) (hp : Product M M.empty (Cantor M) p) :
    S = M.empty ∧ d = M.empty ∧ p = M.empty ∧ Classifiable M M.empty E := by
  refine ⟨h.ext _ _ ?_,h.ext _ _ ?_,h.ext _ _ ?_,fun i hi => (h.empty _ hi).elim⟩
  · intro a
    refine ⟨fun ha => ?_,fun ha => (h.empty _ ha).elim⟩
    obtain ⟨i,hi,_⟩ := (hs a).mp ha
    exact (h.empty i hi).elim
  · intro t
    refine ⟨fun ht => ?_,fun ht => (h.empty _ ht).elim⟩
    obtain ⟨i,_,hi,_⟩ := (hd t).mp ht
    exact (h.empty i hi).elim
  · intro t
    refine ⟨fun ht => ?_,fun ht => (h.empty _ ht).elim⟩
    obtain ⟨i,_,hi,_⟩ := (hp t).mp ht
    exact (h.empty i hi).elim

theorem Rows.preserve (hr : Rows M k E) (h : ZF M) (hs : Family M k E S)
    (hp : Product M k (Cantor M) p) (cat : Category M)
    (sel : Selection M S) : AllPerfect M k E p := by
  intro P pp dP hP
  exact h.taggedBij hp.paired (hr.forward h hs sel hP hp)
    (hr.backward h pp.1 (hr.independent h cat pp) hP hp)

theorem TaggedBij.equinum (e : TaggedBij M a b) : M.Equinum a b := by
  obtain ⟨f,mf,fi,fo,_⟩ := e
  exact ⟨f,mf,fi,fo⟩

theorem TaggedBij.inv (e : TaggedBij M a b) (h : ZF M) (pa : Paired M a) :
    TaggedBij M b a := by
  obtain ⟨f,mf,fi,fo,fp⟩ := e
  have dr : D2 M (fun y x => M.atPair f x y) :=
    fun C _ _ hy hx => Ctx.edge h (C.const _) hx hy
  obtain ⟨g,mg,ev⟩ := h.graph b a dr (by
    intro y hy
    obtain ⟨x,hx,eq⟩ := fo y hy
    exact ⟨x,hx,(h.edge_iff mf _ _).mpr ⟨hx,eq⟩,
      fun z hz e => fi z x hz hx ((h.map_eval mf e).2.trans eq.symm)⟩)
  have right (y) (hy : M.mem y b) := (h.map_eval mf (ev y hy)).2
  refine ⟨g,mg,?_,?_,?_⟩
  · intro x y hx hy eq
    exact (right x hx).symm.trans ((congrArg (M.app f) eq).trans (right y hy))
  · intro x hx
    have hy := (mf.2 _ hx).1
    exact ⟨_,hy,fi _ _ (mg.2 _ hy).1 hx (right _ hy)⟩
  · intro i x hx
    obtain ⟨j,y,eq⟩ := pa _ (mg.2 _ hx).1
    have t := (mg.2 _ hx).1
    have r := right _ hx
    rw [eq] at t r
    obtain ⟨z,ez⟩ := fp j y t
    obtain ⟨rfl,_⟩ := h.ordered_inj (r.symm.trans ez)
    exact ⟨y,eq⟩

theorem TaggedBij.comp (e : TaggedBij M a b) (h : ZF M) (d : TaggedBij M b c) :
    TaggedBij M a c := by
  obtain ⟨f,mf,fi,fo,fp⟩ := e
  obtain ⟨g,mg,gi,go,gp⟩ := d
  obtain ⟨u,mu,ev⟩ := h.comp mf mg
  refine ⟨u,mu,?_,?_,?_⟩
  · intro x y hx hy eq
    rw [ev _ hx,ev _ hy] at eq
    exact fi _ _ hx hy (gi _ _ (mf.2 _ hx).1 (mf.2 _ hy).1 eq)
  · intro z hz
    obtain ⟨y,hy,ey⟩ := go z hz
    obtain ⟨x,hx,ex⟩ := fo y hy
    exact ⟨x,hx,(ev _ hx).trans ((congrArg (M.app g) ex).trans ey)⟩
  · intro i x hx
    obtain ⟨y,ey⟩ := fp _ _ hx
    have hy := (mf.2 _ hx).1
    rw [ey] at hy
    obtain ⟨z,ez⟩ := gp i y hy
    exact ⟨z,(ev _ hx).trans ((congrArg (M.app g) ey).trans ez)⟩

/-- Cardinality specialization for the two perfect sets of 6.2.2.
No omission or disjointness assertion is needed for this part. -/
theorem AllPerfect.cardinality (all : AllPerfect M k E p) (h : ZF M)
    (hd : Tagged M k E (Cantor M) d) (pp : Perfect M P) (pk : Perfect M K)
    (tp : Tagged M k E P dP) (tk : Tagged M k E K dK) :
    TaggedBij M dP d ∧ TaggedBij M dK d ∧ M.Equinum dP d ∧ M.Equinum dK d := by
  have back := (all _ h.perfect _ hd).inv h hd.paired
  have e := (all _ pp _ tp).comp h back
  have f := (all _ pk _ tk).comp h back
  exact ⟨e,f,e.equinum,f.equinum⟩

/-- Conditional reduction only. The missing source bindings are the
sharp HC theorem, ordered constancy, and the three category inputs. -/
theorem qsum_receiver (h : ZF M) (Q : QuotientZero M q)
    (hr : Rows M k E) (hs : Family M k E S)
    (hd : Tagged M k E (Cantor M) d) (hp : Product M k (Cantor M) p)
    (sharp : SharpHC M q)
    (ord : ∀ i, M.Ordinal i → Readout M q i) (real : Readout M q (Cantor M))
    (cat : Category M) : QSum M q k E S d p := by
  have o : Readouts M q := ⟨ord,real,cat.myc.baire h⟩
  have oneTwo := hr.omit h hs Q o
  have twoThree (e : ¬ M.AtMost q S) := (hr.choose h hs sharp e).2
  have threeOne := hr.classify h hs
  have threeFour := hr.preserve h hs hp cat
  have fourFive (all : AllPerfect M k E p) : M.AtMost d p := by
    obtain ⟨f,mf,fi,_⟩ := all _ h.perfect d hd
    exact ⟨f,mf,fi⟩
  have fiveTwo := hr.omit_of_moving h Q o hs hd hp
  have twoOne := fun t => threeOne (twoThree t)
  have oneThree := fun t => twoThree (oneTwo t)
  have oneFour := fun t => threeFour (oneThree t)
  exact ⟨⟨oneTwo,twoOne⟩,⟨oneThree,threeOne⟩,
    ⟨oneFour,fun t => twoOne (fiveTwo (fourFive t))⟩,
    ⟨fun t => fourFive (oneFour t),fun t => twoOne (fiveTwo t)⟩,
    fun t => (hr.choose h hs sharp (oneTwo t)).1,hr.badRow h sharp⟩


/-- Version reduced to the shared powerset readouts. No ordinal union,
Baire intersection, section theorem, or simultaneous independent
embedding is an input to this theorem. The proper 6.1.1 and AD+
bindings are not supplied by this module. -/
theorem qsum_from_ordered (h : ZF M) (Q : QuotientZero M q)
    (hr : Rows M k E) (hs : Family M k E S)
    (hd : Tagged M k E (Cantor M) d) (hp : Product M k (Cantor M) p)
    (sharp : SharpHC M q) (o : Ordered M q)
    (bp : ∀ P R, Perfect M P → BP M P R) (myc : Mycielski M) (homeo : PerfectSquares M) :
    (Classifiable M k E ↔ ¬ M.AtMost q S) ∧
    (Classifiable M k E ↔ Selection M S) ∧
    (Classifiable M k E ↔ AllPerfect M k E p) ∧
    (Classifiable M k E ↔ M.AtMost d p) ∧
    (Classifiable M k E → Orders M S) ∧
    (¬ Classifiable M k E →
      ∃ i r, M.mem i k ∧ Row M E i r ∧ ¬ M.AtMost r (Cantor M) ∧ M.AtMost q r) := by
  have cat : Category M := ⟨bp,fun _ _ _ _ =>
    o.thinUnion h Q myc (homeo.coding h), myc⟩
  exact qsum_receiver h Q hr hs hd hp sharp (o.ord h Q myc) (o _ h.omegaOrd) cat

end IU621
