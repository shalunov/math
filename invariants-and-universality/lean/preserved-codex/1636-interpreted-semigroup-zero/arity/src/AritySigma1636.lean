import ArityLists1636

/-! Measurability on a product indexed by an arbitrary internal set.
Countable closure uses all internal surjections from ω. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]

def Cut {U : Ultra A} (X T : Obj U) (P : Obj U → Prop) :=
  ∀ x, x ∈ T ↔ x ∈ X ∧ P x

def SigmaOn {U : Ultra A} (X M : Obj U) :=
  Sub M (power X) ∧ null U ∈ M ∧ X ∈ M ∧
  (∀ T ∈ M, ∀ S, Cut X S (fun x => x ∉ T) → S ∈ M) ∧
  (∀ D, Listed D → Sub D M → ∀ S, Cut X S (fun x => ∃ T ∈ D, x ∈ T) → S ∈ M)

def BitAt {U : Ultra A} (t i n : Obj U) := ∃ z, Edge t i z ∧ n ∈ z

def Cylinders {U : Ultra A} (I X M : Obj U) :=
  SigmaOn X M ∧ ∀ i ∈ I, ∀ n ∈ naturals U, ∀ S,
    Cut X S (fun t => BitAt t i n) → S ∈ M

def TupleBorel {U : Ultra A} (I X T : Obj U) :=
  Sub T X ∧ ∀ M, Cylinders I X M → T ∈ M

def TupleMap {U : Ultra A} (I X G : Obj U) :=
  Arr G X (reals U) ∧ ∀ n ∈ naturals U, ∃ T,
    Cut X T (fun t => BitAt G t n) ∧ TupleBorel I X T

namespace SectionName
variable {I X M T F : ∀ V : Ultra A, Obj V}

theorem cutting (x : SectionName X) (t : SectionName T)
    {P : ∀ V : Ultra A, Obj V → Prop}
    (h : ∀ a, Local (fun V => P V (obj V a))) :
    Local (fun V => Cut (X V) (T V) (P V)) := by
  unfold Cut
  exact Local.all fun a => ((raw a).belongs t).iff (((raw a).belongs x).and (h a))

theorem sigma (x : SectionName X) (m : SectionName M) :
    Local (fun V => SigmaOn (X V) (M V)) := by
  unfold SigmaOn
  refine (m.contained x.subsets).and ((bottom.belongs m).and ((x.belongs m).and
    (Local.and ?_ ?_)))
  · exact Local.all fun t => ((raw t).belongs m).imp (Local.all fun s =>
      (x.cutting (raw s) (fun a => ((raw a).belongs (raw t)).neg)).imp ((raw s).belongs m))
  · exact Local.all fun d => (raw d).listed.imp (((raw d).contained m).imp
      (Local.all fun s => (x.cutting (raw s) (fun a => Local.ex fun t =>
        ((raw t).belongs (raw d)).and ((raw a).belongs (raw t)))).imp ((raw s).belongs m)))

theorem bit (f : SectionName F) (i : SectionName I) (t : SectionName T) :
    Local (fun V => BitAt (F V) (I V) (T V)) := by
  unfold BitAt
  exact Local.ex fun z => (f.edge i (raw z)).and (t.belongs (raw z))

theorem cylinders (i : SectionName I) (x : SectionName X) (m : SectionName M) :
    Local (fun V => Cylinders (I V) (X V) (M V)) := by
  unfold Cylinders
  exact (x.sigma m).and (Local.all fun j => ((raw j).belongs i).imp
    (Local.all fun n => ((raw n).belongs nat).imp (Local.all fun s =>
      (x.cutting (raw s) (P := fun V a => BitAt a (obj V j) (obj V n)) (fun a => (raw a).bit (raw j) (raw n))).imp ((raw s).belongs m))))

theorem tuple_borel (i : SectionName I) (x : SectionName X) (t : SectionName T) :
    Local (fun V => TupleBorel (I V) (X V) (T V)) := by
  unfold TupleBorel
  exact (t.contained x).and (Local.all fun m =>
    (i.cylinders x (raw m)).imp (t.belongs (raw m)))

theorem tuple_map (i : SectionName I) (x : SectionName X) (f : SectionName F) :
    Local (fun V => TupleMap (I V) (X V) (F V)) := by
  unfold TupleMap
  exact (f.arrow x re).and (Local.all fun n => ((raw n).belongs nat).imp
    (Local.ex fun t => (x.cutting (raw t) (P := fun V a => BitAt (F V) a (obj V n)) (fun a => f.bit (raw a) (raw n))).and
      (i.tuple_borel x (raw t))))
end SectionName
end IU.Model1636.Extension
