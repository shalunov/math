import IUOrdinalConditionalSpine
import IUWholePrefixClassUpper

/-! Borel degrees and the partition of a family of jumps by rank zero.
    A presentation can live in a different universe from its degree. -/
namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Function MeasureTheory Chapter4.Interval
open scoped Classical
noncomputable section
universe u v w

def Retains {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (E : Chapter1.Relation X) : Prop :=
  ∀ D : Set X, MeasurableSet D → ¬ IsMeagre D →
    Chapter1.Reduces E (Chapter1.restrictRel E D)

def InSpectrum.{p,q} {X : Type q} [MeasurableSpace X] (R : Chapter1.Relation X) : Prop :=
  ∃ (Z : Type p) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z),
    Nonempty Z ∧ PolishSpace Z ∧ BorelSpace Z ∧
    ∃ E : Chapter1.Relation Z, Equivalence E ∧ AnalyticSet {p : Z × Z | E p.1 p.2} ∧
      Retains E ∧ Chapter1.Reduces R E ∧ Chapter1.Reduces E R

def Times {X Y : Type*} (E : Chapter1.Relation X) (F : Chapter1.Relation Y) :
    Chapter1.Relation (X × Y) := fun x y => E x.1 y.1 ∧ F x.2 y.2

theorem Times.equivalence {X Y : Type*} {E : Chapter1.Relation X} {F : Chapter1.Relation Y}
    (e : Equivalence E) (f : Equivalence F) : Equivalence (Times E F) :=
  ⟨fun _ => ⟨e.refl _, f.refl _⟩, fun h => ⟨e.symm h.1, f.symm h.2⟩,
    fun h k => ⟨e.trans h.1 k.1, f.trans h.2 k.2⟩⟩

theorem Times.reduces {X Y Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {E : Chapter1.Relation X} {E' : Chapter1.Relation Y}
    {F : Chapter1.Relation Z} {F' : Chapter1.Relation W}
    (hE : Chapter1.Reduces E E') (hF : Chapter1.Reduces F F') :
    Chapter1.Reduces (Times E F) (Times E' F') := by
  obtain ⟨r, mr, hr⟩ := hE
  obtain ⟨s, ms, hs⟩ := hF
  exact ⟨Prod.map r s, mr.prodMap ms, fun x y => (hr x.1 y.1).and (hs x.2 y.2)⟩

theorem InSpectrum.congr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Chapter1.Relation X} {S : Chapter1.Relation Y}
    (h : InSpectrum.{w} R) (hs : Chapter1.Reduces S R) (hr : Chapter1.Reduces R S) :
    InSpectrum.{w} S := by
  obtain ⟨Z, t, m, n, p, b, E, e, a, r, f, g⟩ := h
  exact ⟨Z, t, m, n, p, b, E, e, a, r, hs.trans f, g.trans hr⟩

variable {M : Type v} (L : M → LadderSystem.{u}) (a : M → Ordinal.{u})

abbrev JumpProduct := ∀ m, (FS (L m) (a m)).carrier
def Jumps : Chapter1.Relation (JumpProduct L a) :=
  fun x y => ∀ m, (FS (L m) (a m)).rel (x m) (y m)

/-- All the rank-zero factors together present exactly Cantor equality. -/
theorem zero_degree [Countable M] [Nonempty M] (hz : ∀ m, a m = 0) :
    Chapter1.Reduces (Jumps L a) (@Eq (ℕ → Bool)) ∧
    Chapter1.Reduces (@Eq (ℕ → Bool)) (Jumps L a) := by
  let A := fun m => FS (L m) (a m)
  have hA : A = fun _ => Cantor := funext fun m => by simp [A,hz]
  change (Chapter1.Reduces (fun x y : ∀ m, (A m).carrier => ∀ m, (A m).rel (x m) (y m))
      (@Eq (ℕ → Bool))) ∧
    (Chapter1.Reduces (@Eq (ℕ → Bool))
      (fun x y : ∀ m, (A m).carrier => ∀ m, (A m).rel (x m) (y m)))
  rw [hA]
  obtain ⟨e, he⟩ := exists_surjective_nat M
  obtain ⟨f, mf, hf⟩ := cantorAbsorbs
  constructor
  · refine ⟨fun x => f (fun n => x (e n)),
      mf.comp (measurable_pi_iff.mpr fun n => measurable_pi_apply (e n)), fun x y => ?_⟩
    apply Iff.trans _ (hf (fun n => x (e n)) (fun n => y (e n)))
    exact ⟨fun h n => h (e n), fun h m => by obtain ⟨n,rfl⟩ := he m; exact h n⟩
  · exact ⟨fun x _ => x, measurable_pi_iff.mpr fun _ => measurable_id,
      fun _ _ => ⟨fun h _ => h, fun h => h (Classical.arbitrary M)⟩⟩

theorem InSpectrum.times_empty_jumps {X : Type*} [MeasurableSpace X]
    {R : Chapter1.Relation X} (h : InSpectrum.{w} R) [IsEmpty M] :
    InSpectrum.{w} (Times R (Jumps L a)) := by
  let c : JumpProduct L a := fun m => isEmptyElim m
  exact h.congr ⟨Prod.fst, measurable_fst, fun _ _ =>
    ⟨And.left, fun r => ⟨r, fun m => isEmptyElim m⟩⟩⟩
    ⟨fun x => (x,c), measurable_id.prodMk measurable_const, fun _ _ =>
      ⟨fun r => ⟨r, fun m => isEmptyElim m⟩, And.left⟩⟩

/-- Reassemble both families with the original coordinates and first factor. -/
theorem assemble {X : Type*} [MeasurableSpace X] (R : Chapter1.Relation X)
    (P : M → Prop)
    (h : InSpectrum.{w} (Times
      (Times R (Jumps (fun i : Subtype P => L i) (fun i => a i)))
      (Jumps (fun i : {m // ¬P m} => L i) (fun i => a i)))) :
    InSpectrum.{w} (Times R (Jumps L a)) := by
  let A := fun m => (FS (L m) (a m)).carrier
  let e := MeasurableEquiv.piEquivPiSubtypeProd A P
  let H := Times (Times R (Jumps (fun i : Subtype P => L i) (fun i => a i)))
    (Jumps (fun i : {m // ¬P m} => L i) (fun i => a i))
  let f (x : X × JumpProduct L a) := ((x.1, (e x.2).1), (e x.2).2)
  have mf : Measurable f :=
    (measurable_fst.prodMk (e.measurable.comp measurable_snd).fst).prodMk
      (e.measurable.comp measurable_snd).snd
  have rf (x y) : Times R (Jumps L a) x y ↔ H (f x) (f y) := by
    refine ⟨fun hx => ⟨⟨hx.1, fun i => hx.2 i⟩, fun i => hx.2 i⟩,
      fun hx => ⟨hx.1.1, fun i => ?_⟩⟩
    by_cases hi : P i
    · exact hx.1.2 ⟨i,hi⟩
    · exact hx.2 ⟨i,hi⟩
  let g := fun x : (X × (∀ m : Subtype P, A m)) × (∀ m : {m // ¬P m}, A m) =>
    (x.1.1, e.symm (x.1.2, x.2))
  have mg : Measurable g := measurable_fst.fst.prodMk
    (e.symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  have fg : RightInverse g f := by
    intro x
    simp [f,g]
  exact h.congr ⟨f,mf,rf⟩ ⟨g,mg,fun x y => by rw [rf,fg x,fg y]⟩

end
end InvariantsUniversality.Chapter4.MeagerSpectrum
