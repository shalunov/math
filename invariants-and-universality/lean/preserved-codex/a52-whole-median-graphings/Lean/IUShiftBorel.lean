import IUObservables
/-!
Recognize the pivot by the walls it reverses. This proves a Borel
test for it even though the geometric construction uses choice.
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

namespace Setup
variable (P : Setup G) (A : P.Input) {v w : Nodes G} {h k : Sides G}

variable {C : G.ConnectedComponent}

omit [StandardBorelSpace X] in
theorem pivot_iff (x y : V C) : y = (P.data A C).pivot x ↔
    ∀ h : H C, x ∈ h.val → (y ∈ h.val ↔ ¬ 0 ≤ (P.data A C).gain x h) := by
  have eq (h : H C) (hx : x ∈ h.val) :
      (P.data A C).pivot x ∈ h.val ↔ ¬ 0 ≤ (P.data A C).gain x h := by
    have a : (P.wall C).cube.inside x h := hx
    have q := (P.data A C).pivot_spec a
    rw [Cube.Rows.mem_rev,and_iff_right a] at q
    exact q
  refine ⟨fun e => e.symm ▸ eq,?_⟩
  intro t
  apply cuts_inj P.M x
  ext h
  rw [cut_iff,cut_iff]
  by_cases e : x ∈ h.val
  · rw [t h e, eq h e]
  · simp [e]

theorem pivot_m (mv : Track v) (mw : Track w) :
    Borel (fun t => w t = (P.data A (fiber t)).pivot (v t)) := by
  have b : Borel (fun t => ∀ h : H (fiber t), v t ∈ h.val →
      (w t ∈ h.val ↔ ¬ 0 ≤ (P.data A (fiber t)).gain (v t) h)) := by
    apply P.everySide
    intro h mh
    exact (mh v mv).imp ((mh w mw).iff (Borel.not
      (measurableSet_le measurable_const (P.gain_m A mv mh))))
  exact b.congr (fun t => (P.pivot_iff A _ _).symm)

theorem nearPivot_m (mv : Track v) (mw : Track w) :
    Borel (fun t => d ((P.data A (fiber t)).pivot (v t)) (w t) ≤ P.r) := by
  have b : Borel (fun t => ∃ u, u = (P.data A (fiber t)).pivot (v t) ∧ d u (w t) ≤ P.r) := by
    apply P.B.someNode
    intro u mu
    exact (P.pivot_m A mv mu).and (P.B.d_le mu mw _)
  exact b.congr fun _ => by simp

theorem net_m (mv : Track v) (mw : Track w) (n : ℕ) :
    Borel (fun t => (P.scheme (fiber t)).net
      ((P.data A (fiber t)).admissible (v t)) n (w t)) := by
  induction n generalizing w with
  | zero => exact borel_const False
  | succ n ih =>
    simp only [Scheme.net]
    refine (ih mw).or ((P.admissible_m A mv mw).and (Borel.and ?_ ?_))
    · exact borel_equal.pull (P.mc.comp mw) measurable_const
    · apply P.B.everyNode
      intro u mu
      exact (ih mu).imp (measurableSet_lt (measurable_const (a:=P.r)) (P.B.d_meas mw mu))

def read (P : Setup G) (x : V C) (i : ℕ) : V C :=
  ⟨P.B.atIndex i x.val,in_component x (P.B.index_reach _ _)⟩

def ok (x : V C) (i : ℕ) :=
  (P.scheme C).net ((P.data A C).admissible x) P.m (P.read x i) ∧
    d ((P.data A C).pivot x) (P.read x i) ≤ P.r

def accepts (i : ℕ) (x : X) :=
  P.ok A (⟨x,rfl⟩ : V (G.connectedComponentMk x)) i

theorem accepts_iff (x : V C) (i : ℕ) : P.accepts A i x.val ↔ P.ok A x i := by
  rcases x with ⟨z,hz⟩
  change G.connectedComponentMk z = C at hz
  subst C
  rfl

theorem accept_exists (x : X) : ∃ i, P.accepts A i x := by
  let C := G.connectedComponentMk x
  let u : V C := ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := (P.data A C).anchors_exist
  obtain ⟨i,hi⟩ := (P.B.index_iff _ _).mp (compReach u (a u))
  have eq : P.read u i = a u := Subtype.ext hi
  refine ⟨i,(P.accepts_iff A u i).mpr ?_⟩
  rw [ok,eq]
  exact ha u

theorem isolation (x : X) (i : ℕ) (e : ¬ P.accepts A i x) : ∃ y, G.Adj x y := by
  obtain ⟨n,hn⟩ := P.accept_exists A x
  let C := G.connectedComponentMk x
  let u : V C := ⟨x,rfl⟩
  have q : P.read u n ≠ P.read u i := by
    intro h
    have t := (P.accepts_iff A u n).mp hn
    apply e
    apply (P.accepts_iff A u i).mpr
    rw [ok,← h]
    exact t
  have w : ∃ z : V C, u ≠ z := by
    by_cases a : u = P.read u n
    · exact ⟨P.read u i,fun t => q (a.symm.trans t)⟩
    · exact ⟨P.read u n,a⟩
  obtain ⟨z,hz⟩ := w
  obtain ⟨v,hv,_⟩ := d_step hz
  exact ⟨v.val,dist_eq_one_iff_adj.mp hv⟩

theorem accepts_m (i : ℕ) : Borel (P.accepts A i) := by
  have m : Borel (fun t : Tip G => P.accepts A i t.val.1) :=
    (P.net_m A (init_m _) (P.B.point_m i) P.m).and
      (P.nearPivot_m A (init_m _) (P.B.point_m i))
  have h : BorelRel (fun x y => G.Adj x y ∧ ¬ P.accepts A i x) := by
    have q := (MeasurableEmbedding.subtype_coe P.B.adj).measurableSet_image' m.not
    refine q.congr (Set.ext fun p => ?_)
    exact ⟨fun ⟨t,e,eq⟩ => eq ▸ ⟨t.property,e⟩,fun e => ⟨⟨p,e.1⟩,e.2,rfl⟩⟩
  have b : Borel (fun x => ∃ y, G.Adj x y ∧ ¬ P.accepts A i x) :=
    Quant.ex P.B.quant measurable_id (P:=fun x y => G.Adj x y ∧ ¬ P.accepts A i x)
      (fun _ _ a => a.1.reachable) h
  exact b.not.congr fun x => ⟨fun e => by_contradiction fun hn =>
    let ⟨y,hy⟩ := P.isolation A x i hn
    e ⟨y,hy,hn⟩,fun ht ⟨_,_,hn⟩ => hn ht⟩

end Setup
end IUMedian
