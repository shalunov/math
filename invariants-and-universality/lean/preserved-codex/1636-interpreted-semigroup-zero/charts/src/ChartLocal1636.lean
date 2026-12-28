import ChartChoice1636

/-! Local truth values for the entire bimeasurable chart and the
conjugated operation, including quantifiers over all internal σ-algebras. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]

def Converted {V : Ultra A} (G R F : Obj V) :=
  ∀ t y z, Edge G t y → (Edge R y z ↔ Edge F t z)

def ChartData {V : Ultra A} (I c m : Obj V) :=
  ∃ X Y F, c = opair X (opair Y F) ∧
    ∃ G H R, m = opair G (opair H R) ∧ Presentation I X G H ∧ CantorMap R ∧ Converted G R F

namespace SectionName
variable {I F G H X N B C M : ∀ V : Ultra A, Obj V}

theorem output_sigma (n : SectionName N) : Local (fun V => OutputSigma (N V)) := by
  unfold OutputSigma
  exact (re.sigma n).and (Local.all fun i => ((raw i).belongs nat).imp
    (Local.all fun s => (re.cutting (raw s) (P := fun V y => obj V i ∈ y)
      (fun y => (raw i).belongs (raw y))).imp ((raw s).belongs n)))

theorem output (b : SectionName B) : Local (fun V => OutputBorel (B V)) := by
  unfold OutputBorel
  exact (b.contained re).and (Local.all fun n => (raw n).output_sigma.imp (b.belongs (raw n)))

theorem tmeas (i : SectionName I) (x : SectionName X) (g : SectionName G) :
    Local (fun V => TupleMeasurable (I V) (X V) (G V)) := by
  unfold TupleMeasurable
  exact (g.arrow x re).and (Local.all fun b => (raw b).output.imp (Local.ex fun t =>
    (g.pull x (raw b) (raw t)).and (i.tuple_borel x (raw t))))

theorem readable (i : SectionName I) (x : SectionName X) (h : SectionName H) :
    Local (fun V => Readable (I V) (X V) (H V)) := by
  unfold Readable
  exact (h.arrow re x).and (Local.all fun b => (i.tuple_borel x (raw b)).imp
    (Local.ex fun t => (h.pull re (raw b) (raw t)).and (raw t).output))

theorem present (i : SectionName I) (x : SectionName X) (g : SectionName G) (h : SectionName H) :
    Local (fun V => Presentation (I V) (X V) (G V) (H V)) := by
  unfold Presentation
  exact (i.tmeas x g).and ((i.readable x h).and (Local.all fun a => Local.all fun b =>
    (g.edge (raw a) (raw b)).iff (h.edge (raw b) (raw a))))

theorem cantor (f : SectionName F) : Local (fun V => CantorMap (F V)) := by
  unfold CantorMap
  exact (f.arrow re re).and (Local.all fun b => (raw b).output.imp (Local.ex fun t =>
    (f.pull re (raw b) (raw t)).and (raw t).output))

theorem converted (g : SectionName G) (r : SectionName H) (f : SectionName F) :
    Local (fun V => Converted (G V) (H V) (F V)) := by
  unfold Converted
  exact Local.all fun t => Local.all fun y => Local.all fun z =>
    (g.edge (raw t) (raw y)).imp ((r.edge (raw y) (raw z)).iff (f.edge (raw t) (raw z)))

theorem charted (i : SectionName I) (c : SectionName C) (m : SectionName M) :
    Local (fun V => ChartData (I V) (C V) (M V)) := by
  unfold ChartData
  exact Local.ex fun x => Local.ex fun y => Local.ex fun f =>
    (c.equal ((raw x).ordered ((raw y).ordered (raw f)))).and
      (Local.ex fun g => Local.ex fun h => Local.ex fun r =>
        (m.equal ((raw g).ordered ((raw h).ordered (raw r)))).and
          ((i.present (raw x) (raw g) (raw h)).and ((raw r).cantor.and
            ((raw g).converted (raw r) (raw f)))))
end SectionName
end IU.Model1636.Extension
