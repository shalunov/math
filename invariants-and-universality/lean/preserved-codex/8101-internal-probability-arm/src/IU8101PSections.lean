import IU8101PSplit
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J G μ U : M.obj}

theorem section_diff (X I J U V x : M.obj) :
    sectionAt M X I J (ClopenDiff M U V) x =
    ClopenDiff M (sectionAt M X I J U x) (sectionAt M X I J V x) := by
  apply M.ext
  intro y
  simp only [section_spec,clopenDiff_spec]
  tauto

def sectionRoster (M : Model.{u}) (X I J G x : M.obj) :=
  tab M M.omega fun i => sectionAt M X I J (read M G i) x

theorem roster_internal (X I J G : M.obj) : Internal M (sectionRoster M X I J G) := by
  intro Δ W x v
  apply vTab (V.const _)
  apply vPart (V.const _)
  exact (patchV I v.up.up.up.up.up (V.last _)).mem ((V.const _).rd (V.last W.up.up).up.up)

theorem sectionRoster_spec (X I J G x : M.obj) :
    On M M.omega (sectionRoster M X I J G x) ∧ ∀ i : N M,
    read M (sectionRoster M X I J G x) i.v = sectionAt M X I J (read M G i.v) x := by
  have d : V (base M) (fun i => sectionAt M X I J (read M G i) x) := by
    apply vPart (V.const _)
    exact (patchV I (V.const x) (V.last _)).mem ((V.const _).rd (V.root M).up.up)
  have b := tab_spec M.omega d
  exact ⟨b.1,fun i => b.2 _ i.ok⟩

theorem section_series (p : Codes M X Dm C R) (a : Split M I J)
    (m : ChartLaw (piChart M X Dm J) μ)
    (g : ∀ i : N M, Event (piChart M X Dm M.omega) (read M G i.v))
    (d : DisjointRoster M G) (b : Joins M G U) (e : Event (piChart M X Dm M.omega) U)
    (l : ∀ i : N M, Levels (piChart M X Dm I) (mass M X I J μ (read M G i.v))) :
    Levels (piChart M X Dm I) (mass M X I J μ U) := by
  let H := sectionRoster M X I J G
  have t (x : M.obj) := sectionRoster_spec X I J G x
  have c (x : Pt M (Part M X I)) (i : N M) :
      Event (piChart M X Dm J) (read M (H x.val) i.v) := by
    unfold H
    rw [(t _).2]
    exact section_event p a (g i) x.property
  refine levels_series (F:=fun x => Values M μ (H x))
    (fun k => vValues μ (roster_internal X I J G k)) ?_ ?_ (mass_internal _ _ _ _ _) ?_
  · intro x
    constructor
    · intro z
      rw [Values,internal_graph_spec ((V.const μ).rd ((V.const (H x.val)).rd (V.root M))) z]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      exact iff_of_eq (congrArg (fun r => z = M.ordered i r) (values_read μ (H x.val) ⟨i,hi⟩).symm)
    intro i hi
    rw [values_read _ _ ⟨i,hi⟩]
    exact m.cuts _ (c x ⟨i,hi⟩)
  · intro i
    apply (l i).equal
    intro x
    unfold mass H
    rw [values_read,(t _).2]
  intro x
  apply m.sum (H x.val) _ (t _).1 (c x) (section_event p a e x.property)
  · intro i j h y k
    unfold H at k
    rw [(t _).2,(t _).2,section_spec,section_spec] at k
    exact d i j h _ ⟨k.1.2,k.2.2⟩
  intro y
  rw [section_spec,b]
  unfold H
  simp only [(t _).2,section_spec]
  exact ⟨fun ⟨u,i,h⟩ => ⟨i,u,h⟩,fun ⟨i,u,h⟩ => ⟨u,i,h⟩⟩

theorem mass_bounds (p : Codes M X Dm C R) (a : Split M I J) (m : ChartLaw (piChart M X Dm J) μ)
    (e : Event (piChart M X Dm M.omega) U) (x : Pt M (Part M X I)) :
    M.mem (mass M X I J μ U x.val) (NumberCuts M) ∧ M.sub (mass M X I J μ U x.val) (CutOne M) :=
  ⟨m.cuts _ (section_event p a e x.property),pi_bound p (tail_sub a) m (section_event p a e x.property)⟩

theorem mass_levels (p : Codes M X Dm C R) (a : Split M I J) (m : ChartLaw (piChart M X Dm J) μ)
    (e : Event (piChart M X Dm M.omega) U) : Levels (piChart M X Dm I) (mass M X I J μ U) := by
  refine by_rect (P:=fun E => Levels (piChart M X Dm I) (mass M X I J μ E))
    p (fun _ h => h) (fun v => levelsD _ _ _ (vMass _ _ _ _ v.up.up.up.up (V.last _)))
    ?_ (fun _ g => rect_levels p a m g) ?_ (fun _ _ _ => section_series p a m) e
  · apply (levels_const _ M.empty).equal
    intro x
    have h : sectionAt M X I J M.empty ((piChart M X Dm I).addr x) = M.empty :=
      M.ext _ _ fun y => (section_spec _ _ _ _ _ _ _).trans
        (iff_of_false (fun g => M.empty_spec _ g.2) (M.empty_spec _))
    rw [mass,h,m.empty]
  intro E F u v h w l k
  apply l.diff k (mass_internal _ _ _ _ _) (mass_internal _ _ _ _ _) (mass_internal _ _ _ _ _)
    (mass_bounds p a m w) (mass_bounds p a m v)
  intro x
  unfold mass
  rw [section_diff]
  apply pi_diff p (tail_sub a) m (section_event p a u x.property) (section_event p a v x.property)
  exact fun y b => (section_spec _ _ _ _ _ _ _).mpr
    ⟨((section_spec _ _ _ _ _ _ _).mp b).1,h _ ((section_spec _ _ _ _ _ _ _).mp b).2⟩

def positiveHeads (M : Model.{u}) (X I J μ U : M.obj) :=
  Chart.part M (Part M X I) fun x => PositiveCut M (mass M X I J μ U x)

theorem section_law_graph (p : Codes M X Dm C R) (a : Split M I J)
    (m : ChartLaw (piChart M X Dm J) μ) (e : Event (piChart M X Dm M.omega) U) :
    (∃ H, IU882.Maps M (Part M X I) (NumberCuts M) H ∧ Levels (piChart M X Dm I) (read M H) ∧
      ∀ x, M.mem x (Part M X I) → read M H x = read M μ (sectionAt M X I J U x)) ∧
    Event (piChart M X Dm I) (positiveHeads M X I J μ U) ∧
    ∀ x, M.mem x (positiveHeads M X I J μ U) ↔
      M.mem x (Part M X I) ∧ PositiveCut M (read M μ (sectionAt M X I J U x)) := by
  have b := mass_levels p a m e
  have t := levels_positive (mass_internal _ _ _ _ _) b (fun x => (mass_bounds p a m e x).1)
  obtain ⟨u,k⟩ := tab_spec (Part M X I) (mass_internal X I J μ U (V.root M))
  exact ⟨⟨_,⟨u,fun x h => by rw [k _ h];exact (mass_bounds p a m e ⟨x,h⟩).1⟩,
    b.equal (fun x => (k _ x.property).symm),k⟩,event_cut t,Chart.part_spec t.1⟩

end IU8101.FO.Probability
