import WindowPattern1636

/-! Truth values of the full internal pattern assertion, including the
unbounded quantification over the realizing sequences. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
namespace SectionName
variable {A : Type} [CompleteBooleanAlgebra A] {B C D P S T F : ∀ V : Ultra A, Obj V}

theorem at_card (κ : Cardinal.{0}) : SectionName (fun V : Ultra A => card V κ) :=
  raw (oname κ.ord)

theorem link (b : SectionName B) (t : SectionName T) (c : SectionName C) (d : SectionName D) :
    Local (fun V => Link (B V) (T V) (C V) (D V)) := b.edge t (c.ordered d)

theorem test3 (b : SectionName B) (t : SectionName T) (c : SectionName C)
    (d : SectionName D) (s : SectionName S) :
    Local (fun V => Test3 (B V) (T V) (C V) (D V) (S V)) :=
  b.edge t (c.ordered (d.ordered s))

theorem excludes (b : SectionName B) (c : SectionName C) (d : SectionName D) :
    Local (fun V => Exclusion (B V) (C V) (D V)) := by
  unfold Exclusion
  exact Local.all fun t => ((raw t).belongs (at_card lam)).imp
    (Local.all fun x => Local.all fun y => Local.all fun z => Local.all fun w =>
      (b.link (raw t) (raw x) (raw y)).imp ((c.link (raw t) (raw y) (raw z)).imp
        ((c.link (raw t) (raw y) (raw w)).imp (d.test3 (raw t) (raw x) (raw z) (raw w)).neg)))

theorem line_at (b : SectionName B) (c : SectionName C) (p : SectionName P)
    (s : SectionName S) (t : SectionName T) (a : SectionName F) :
    Local (fun V => LineAt (B V) (C V) (P V) (S V) (T V) (F V)) := by
  unfold LineAt Entry
  exact Local.all fun v => Local.all fun i => Local.all fun k =>
    (p.edge ((raw v).ordered (raw i)) (raw k)).imp (Local.all fun x => Local.all fun w =>
      (a.edge (raw i) (raw x)).imp ((a.edge (raw k) (raw w)).imp
        ((((raw v).belongs s).neg.imp (b.link t (raw x) (raw w))).and
          (((raw v).belongs s).imp (c.link t (raw x) (raw w))))))

theorem triple_at (d : SectionName D) (p : SectionName P)
    (s : SectionName S) (t : SectionName T) (a : SectionName F) :
    Local (fun V => TripleAt (D V) (P V) (S V) (T V) (F V)) := by
  unfold TripleAt Entry
  exact Local.all fun v => Local.all fun i => Local.all fun j => Local.all fun k =>
    (p.edge ((raw v).ordered (raw i)) (raw k)).imp
      ((p.edge ((raw v).ordered (raw j)) (raw k)).imp (((raw i).belongs (raw j)).imp
        (((raw v).belongs s).neg.imp (Local.all fun x => Local.all fun z => Local.all fun w =>
          (a.edge (raw i) (raw x)).imp ((a.edge (raw j) (raw z)).imp
            ((a.edge (raw k) (raw w)).imp (d.test3 t (raw x) (raw z) (raw w))))))))

theorem pattern_at (b : SectionName B) (c : SectionName C) (d : SectionName D)
    (p : SectionName P) (s : SectionName S) (t : SectionName T) (a : SectionName F) :
    Local (fun V => PatternAt (B V) (C V) (D V) (P V) (S V) (T V) (F V)) :=
  (a.arrow (at_card lam) (at_card lam)).and
    ((b.line_at c p s t a).and (d.triple_at p s t a))

theorem patterns (b : SectionName B) (c : SectionName C) (d : SectionName D)
    (p : SectionName P) :
    Local (fun V => AllPatterns (B V) (C V) (D V) (P V)) := by
  unfold AllPatterns
  exact Local.all fun s => ((raw s).belongs (at_card nu).subsets).imp
    (Local.ex fun t => ((raw t).belongs (at_card lam)).and (Local.ex fun a =>
      b.pattern_at c d p (raw s) (raw t) (raw a)))
end SectionName
end IU.Model1636.Extension
