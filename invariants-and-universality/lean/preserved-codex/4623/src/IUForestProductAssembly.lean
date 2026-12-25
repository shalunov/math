import IUForestProductCarrier
import IUForestProductCell

/-! Passing the coordinatewise Borel reductions through the injective
    diagram product. -/
namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Function MeasureTheory Chapter4.Interval
open scoped Classical
noncomputable section
universe u v w

variable {M : Type v} (L : M → LadderSystem.{u}) (F : PrintedForestDiagramSpec.{u,v} M)

abbrev GenericAt (m : M) := ↥(printedGenericDiagrams (F.diagram m))
abbrev TopAt (m : M) := Chapter1.restrictRel
  (Interval.Prefix (F.diagram m) (F.height m)) (printedGenericDiagrams (F.diagram m))

/-- Collect the degree witnesses for each coordinate using exactly the
    induced measurable space on the injective product. -/
theorem degree_of_each
    (h : ∀ m, Chapter1.Reduces (FS (F.ladder m) (F.height m)).rel (TopAt F m) ∧
      Chapter1.Reduces (TopAt F m) (FS (F.ladder m) (F.height m)).rel) :
    Chapter1.Reduces (Jumps L F.height) F.onGeneric ∧
      Chapter1.Reduces F.onGeneric (Jumps L F.height) := by
  have fwd (m : M) : Chapter1.Reduces (FS (L m) (F.height m)).rel (TopAt F m) := by
    have left : Chapter1.Reduces (FS (L m) (F.height m)).rel
        (FS (F.ladder m) (F.height m)).rel := fsChangeLadders _ _ _ (F.count m)
    exact left.trans (h m).1
  have rev (m : M) : Chapter1.Reduces (TopAt F m) (FS (L m) (F.height m)).rel := by
    have right : Chapter1.Reduces (FS (F.ladder m) (F.height m)).rel
        (FS (L m) (F.height m)).rel := fsChangeLadders _ _ _ (F.count m)
    exact (h m).2.trans right
  choose f mf hf using fwd
  choose g mg hg using rev
  let i (x : JumpProduct L F.height) : F.genericSpace :=
    ⟨fun m => (f m (x m)).1, fun m => (f m (x m)).2⟩
  let p (m : M) (x : F.genericSpace) : GenericAt F m := ⟨x.1 m,x.2 m⟩
  have mp (m : M) : Measurable (p m) :=
    ((measurable_pi_apply m).comp measurable_subtype_coe).subtype_mk
  exact ⟨⟨i,(measurable_pi_iff.mpr fun m =>
      (mf m).subtype_val.comp (measurable_pi_apply m)).subtype_mk,
      fun x y => forall_congr' fun m => hf m (x m) (y m)⟩,
    ⟨fun x m => g m (p m x),measurable_pi_iff.mpr fun m => (mg m).comp (mp m),
      fun x y => forall_congr' fun m => hg m (p m x) (p m y)⟩⟩

/-- Check the reduction into the given restriction using the comparison
    between *different* parameters. -/
theorem product_reduction
    {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {E : Chapter1.Relation Z} (hE : Retains E)
    (D : Set (Z × F.genericSpace))
    {W : Set Z} (oW : IsOpen W) (nW : W.Nonempty)
    {B : Set W} (gB : IsGδ B) (dB : Dense B)
    (h : B × F.Space × (ℕ → Bool) → F.genericSpace) (mh : Measurable h)
    (rangeD : ∀ p, (p.1.1.1, (h p).1) ∈ Prod.map id (Subtype.val : F.genericSpace → F.Space) '' D)
    (compare : ∀ p q m, Interval.Prefix (F.diagram m) (F.height m) ((h p).1 m) ((h q).1 m) ↔
      Interval.Prefix (F.diagram m) (F.height m) (p.2.1 m) (q.2.1 m)) :
    Chapter1.Reduces (Times E F.onGeneric) (Chapter1.restrictRel (Times E F.onGeneric) D) := by
  obtain ⟨r,mr,er⟩ := hE.into_dense oW nW gB dB
  let t (x : Z × F.genericSpace) := (r x.1,x.2.1,fun _ : ℕ => false)
  have mt : Measurable t := (mr.comp measurable_fst).prodMk
    (measurable_snd.subtype_val.prodMk measurable_const)
  let out (x : Z × F.genericSpace) := ((r x.1).1.1,h (t x))
  have mout : Measurable out :=
    (mr.subtype_val.subtype_val.comp measurable_fst).prodMk (mh.comp mt)
  have hin (x : Z × F.genericSpace) : out x ∈ D := by
    obtain ⟨y,hy,he⟩ := rangeD (t x)
    have hy₁ := congrArg Prod.fst he
    have hy₂ := congrArg Prod.snd he
    have eq : y = out x := Prod.ext hy₁ (Subtype.ext hy₂)
    exact eq ▸ hy
  exact ⟨fun x => ⟨out x,hin x⟩,mout.subtype_mk,
    fun x y => (er x.1 y.1).and (forall_congr' fun m => (compare (t x) (t y) m).symm)⟩

end
end InvariantsUniversality.Chapter4.MeagerSpectrum
