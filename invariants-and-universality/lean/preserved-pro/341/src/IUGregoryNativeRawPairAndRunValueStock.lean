import IUGregoryCanonicalDeltaWFPartCore
import IUGregoryActualCanonicalSharedTypedRawShape
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

def bOr {n : ℕ} (p q : DeltaFormula n) : DeltaFormula n :=
  .neg (.and (.neg p) (.neg q))

theorem realize_bOr {D : Type u} (R : D → D → Prop)
    {n : ℕ} (p q : DeltaFormula n) (t : Fin n → D) :
    (p.bOr q).realize R t ↔ p.realize R t ∨ q.realize R t := by
  simp only [DeltaFormula.bOr,DeltaFormula.realize]
  tauto

def bImp {n : ℕ} (p q : DeltaFormula n) : DeltaFormula n :=
  p.neg.bOr q

theorem realize_bImp {D : Type u} (R : D → D → Prop)
    {n : ℕ} (p q : DeltaFormula n) (t : Fin n → D) :
    (p.bImp q).realize R t ↔ (p.realize R t → q.realize R t) := by
  simp only [bImp,realize_bOr,DeltaFormula.realize]
  tauto

def bExists {n : ℕ} (b : Fin n)
    (f : (Fin n → Fin (n+1)) → Fin (n+1) → DeltaFormula (n+1)) : DeltaFormula n :=
  .boundedExists b (f Fin.castSucc (Fin.last n))

def bAll {n : ℕ} (b : Fin n)
    (f : (Fin n → Fin (n+1)) → Fin (n+1) → DeltaFormula (n+1)) : DeltaFormula n :=
  (bExists b (fun up x => (f up x).neg)).neg

theorem realize_bExists {D : Type u} (R : D → D → Prop) {n : ℕ} (b : Fin n)
    (f : (Fin n → Fin (n+1)) → Fin (n+1) → DeltaFormula (n+1)) (t : Fin n → D) :
    (bExists b f).realize R t ↔ ∃ a, R a (t b) ∧ (f Fin.castSucc (Fin.last n)).realize R (Fin.snoc t a) :=
  Iff.rfl

theorem realize_bAll {D : Type u} (R : D → D → Prop) {n : ℕ} (b : Fin n)
    (f : (Fin n → Fin (n+1)) → Fin (n+1) → DeltaFormula (n+1)) (t : Fin n → D) :
    (bAll b f).realize R t ↔ ∀ a, R a (t b) → (f Fin.castSucc (Fin.last n)).realize R (Fin.snoc t a) := by
  simp only [bAll,DeltaFormula.realize,realize_bExists]
  push Not
  rfl

def singletonSet {n : ℕ} (s x : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem x s).and (bAll s (fun up y => .equal y (up x)))

def twoSet {n : ℕ} (s x y : Fin n) : DeltaFormula n :=
  ((DeltaFormula.mem x s).and (DeltaFormula.mem y s)).and
    (bAll s (fun up z => (DeltaFormula.equal z (up x)).bOr (.equal z (up y))))

theorem realize_singletonSet {D : Type u} (R : D → D → Prop) {n : ℕ}
    (s x : Fin n) (t : Fin n → D) :
    (singletonSet s x).realize R t ↔ ∀ a, R a (t s) ↔ a=t x := by
  simp only [singletonSet, DeltaFormula.realize, realize_bAll, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨hx,h⟩ a => ⟨h a,fun e => e.symm ▸ hx⟩,fun h =>
    ⟨(h _).mpr rfl,fun a => (h a).mp⟩⟩

theorem realize_twoSet {D : Type u} (R : D → D → Prop) {n : ℕ}
    (s x y : Fin n) (t : Fin n → D) :
    (twoSet s x y).realize R t ↔ ∀ a, R a (t s) ↔ a=t x ∨ a=t y := by
  simp only [twoSet, DeltaFormula.realize, realize_bAll, realize_bOr,
    Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨⟨hx,hy⟩,h⟩ a =>
    ⟨h a,fun q => q.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩,
    fun h => ⟨⟨(h _).mpr (Or.inl rfl),(h _).mpr (Or.inr rfl)⟩,fun a => (h a).mp⟩⟩

def actualPair {n : ℕ} (p x y : Fin n) : DeltaFormula n :=
  bExists p (fun up s => bExists (up p) (fun up' q =>
    (singletonSet (up' s) ((up' ∘ up) x)).and
      ((twoSet q ((up' ∘ up) x) ((up' ∘ up) y)).and
        (twoSet ((up' ∘ up) p) (up' s) q))))

theorem realize_actualPair {D : Type u} (R : D → D → Prop) {n : ℕ}
    (p x y : Fin n) (t : Fin n → D) :
    (actualPair p x y).realize R t ↔ ModelsSetPair R (t p) (t x) (t y) := by
  simp only [actualPair,realize_bExists,DeltaFormula.realize,realize_singletonSet,
    realize_twoSet,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · rintro ⟨s,_,q,_,hs,hq,hp⟩
    exact ⟨s,q,hs,hq,hp⟩
  · rintro ⟨s,q,hs,hq,hp⟩
    exact ⟨s,(hp _).mpr (Or.inl rfl),q,(hp _).mpr (Or.inr rfl),hs,hq,hp⟩

end DeltaFormula

def RawRunValue {D : Type u} (R : D → D → Prop) (graph x y : D) : Prop :=
  ∃ i, R i graph ∧ ModelsSetPair R i x y

def RawRunGraphOn {D : Type u} (R : D → D → Prop) (dom graph : D) : Prop :=
  (∀ i, R i graph → ∃ x y, R x dom ∧ ModelsSetPair R i x y) ∧
  ∀ x, R x dom → ∃ y, RawRunValue R graph x y

def RawRunFunctional {D : Type u} (R : D → D → Prop) (graph : D) : Prop :=
  ∀ x y z, RawRunValue R graph x y → RawRunValue R graph x z → y=z

namespace DeltaFormula

def rawRunValue {n : ℕ} (graph x y : Fin n) : DeltaFormula n :=
  bExists graph (fun up i => actualPair i (up x) (up y))

theorem realize_rawRunValue {D : Type u} (R : D → D → Prop)
    {n : ℕ} (graph x y : Fin n) (t : Fin n → D) :
    (rawRunValue graph x y).realize R t ↔ RawRunValue R (t graph) (t x) (t y) := by
  simp [rawRunValue,RawRunValue,realize_bExists,realize_actualPair]

end DeltaFormula

end InvariantsUniversality.GregoryFragment
