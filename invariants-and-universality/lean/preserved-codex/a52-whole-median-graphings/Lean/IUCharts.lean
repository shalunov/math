import IUComponent
/-!
Observers with an incident edge. The edge is a default valid code for
a halfspace. Every predicate ultimately tested will be independent of
this default. Isolated vertices will be handled by reflexivity.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]
variable [StandardBorelSpace X]

abbrev Tip (G : SimpleGraph X) := {p : X × X // G.Adj p.1 p.2}
def fiber (t : Tip G) := G.connectedComponentMk t.val.1
abbrev Nodes (G : SimpleGraph X) := ∀ t : Tip G, V (fiber t)
abbrev Sides (G : SimpleGraph X) := ∀ t : Tip G, H (fiber t)
def Track (v : Nodes G) : Prop := Measurable (fun t => (v t).val)
def TestSide (h : Sides G) : Prop :=
  ∀ v : Nodes G, Track v → Borel (fun t => v t ∈ (h t).val)

def initial (G : SimpleGraph X) : Nodes G := fun t => ⟨t.val.1,rfl⟩
def terminal (G : SimpleGraph X) : Nodes G :=
  fun t => ⟨t.val.2,ConnectedComponent.sound t.property.reachable.symm⟩

omit [StandardBorelSpace X] in
theorem init_m (G : SimpleGraph X) : Track (initial G) := measurable_subtype_coe.fst

omit [StandardBorelSpace X] in
theorem term_m (G : SimpleGraph X) : Track (terminal G) := measurable_subtype_coe.snd

namespace BG
variable (B : BG G) {v w : Nodes G} {h k : Sides G}

def point (t : Tip G) (n : ℕ) : V (fiber t) :=
  ⟨B.atIndex n t.val.1, ConnectedComponent.sound (B.index_reach n _).symm⟩

theorem point_m (n : ℕ) : Track (fun t => B.point t n) :=
  (B.index_meas n).comp (init_m G)

theorem point_onto (t : Tip G) : Function.Surjective (B.point t) := by
  intro v
  obtain ⟨i,hi⟩ := (B.index_iff _ _).mp (compReach (initial G t) v)
  exact ⟨i,Subtype.ext hi⟩

include B

theorem everyNode {p : ∀ t : Tip G, V (fiber t) → Prop}
    (m : ∀ v : Nodes G, Track v → Borel (fun t => p t (v t))) :
    Borel (fun t => ∀ u, p t u) :=
  expandAll B.point B.point_onto (fun n => m _ (B.point_m n))

theorem someNode {p : ∀ t : Tip G, V (fiber t) → Prop}
    (m : ∀ v : Nodes G, Track v → Borel (fun t => p t (v t))) :
    Borel (fun t => ∃ u, p t u) :=
  expandEx B.point B.point_onto (fun n => m _ (B.point_m n))

theorem d_le (mv : Track v) (mw : Track w) (n : ℕ) :
    Borel (fun t => d (v t) (w t) ≤ n) :=
  ((B.near n).pull mv mw).congr (fun _ => d_near.symm)

theorem d_meas (mv : Track v) (mw : Track w) :
    Measurable (fun t => d (v t) (w t)) := by
  apply measurable_to_countable'
  intro n
  have pred := borel_all (fun m => (borel_const (m < n)).imp (B.d_le mv mw m).not)
  exact ((B.d_le mv mw n).and pred).congr fun t => by
    change _ ↔ d (v t) (w t) = n
    exact ⟨fun ⟨a,b⟩ => le_antisymm a (le_of_not_gt fun h => b _ h le_rfl),
      fun a => ⟨a.le,fun _ l => (l.trans_eq a.symm).not_ge⟩⟩

theorem angle (mh : TestSide h) (mk : TestSide k) :
    Borel (fun t => h t ≤ k t) := by
  exact B.everyNode (p:=fun t z => z ∈ (h t).val → z ∈ (k t).val)
    (fun v mv => (mh v mv).imp (mk v mv))

theorem side_eq (mh : TestSide h) (mk : TestSide k) :
    Borel (fun t => h t = k t) :=
  ((B.angle mh mk).and (B.angle mk mh)).congr fun _ => le_antisymm_iff.symm

end BG

namespace Setup
variable (P : Setup G)

def edgeSide (t : Tip G) (a : ℕ × ℕ) : H (fiber t) :=
  let u := P.B.point t a.1
  let v := P.B.point t a.2
  if h : d u v = 1 then ⟨front u v,left_side P.M h⟩
  else ⟨front (initial G t) (terminal G t),left_side P.M (dist_eq_one_iff_adj.mpr t.property)⟩

theorem edgeSide_onto (t : Tip G) : Function.Surjective (P.edgeSide t) := by
  intro h
  obtain ⟨u,v,e,q⟩ := code P.M h
  obtain ⟨i,rfl⟩ := P.B.point_onto t u
  obtain ⟨j,rfl⟩ := P.B.point_onto t v
  refine ⟨(i,j),Subtype.ext ?_⟩
  simp only [edgeSide,dite_eq_left e]
  exact q.symm

theorem edgeSide_m (a : ℕ × ℕ) : TestSide (fun t => P.edgeSide t a) := by
  intro v mv
  have q : Borel (fun t => d (P.B.point t a.1) (P.B.point t a.2) = 1) :=
    measurableSet_eq_fun (P.B.d_meas (P.B.point_m _) (P.B.point_m _)) measurable_const
  have l : Borel (fun t => d (v t) (P.B.point t a.1) < d (v t) (P.B.point t a.2)) :=
    measurableSet_lt (P.B.d_meas mv (P.B.point_m _)) (P.B.d_meas mv (P.B.point_m _))
  have b : Borel (fun t => d (v t) (initial G t) < d (v t) (terminal G t)) :=
    measurableSet_lt (P.B.d_meas mv (init_m _)) (P.B.d_meas mv (term_m _))
  apply ((q.and l).or (q.not.and b)).congr
  intro t
  by_cases e : d (P.B.point t a.1) (P.B.point t a.2) = 1 <;> simp [edgeSide,e,front]

include P in
theorem everySide {p : ∀ t : Tip G, H (fiber t) → Prop}
    (m : ∀ h : Sides G, TestSide h → Borel (fun t => p t (h t))) :
    Borel (fun t => ∀ h, p t h) :=
  expandAll P.edgeSide P.edgeSide_onto (fun a => m _ (P.edgeSide_m a))

end Setup
end IUMedian
