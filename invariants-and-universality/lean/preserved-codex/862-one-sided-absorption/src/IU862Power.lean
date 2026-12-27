import IU862Represented
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

/-- A constant internal roster, including at nonstandard positions. -/
def repeatGraph (M : Model.{u}) (x : M.obj) :=
  InternalGraph M M.omega fun _ => x

theorem repeatGraph_spec (x : M.obj) :
    GraphOn M M.omega (repeatGraph M x) (fun _ => x) :=
  internal_graph_spec (V.const x)

theorem repeatGraph_maps {x X : M.obj} (h : M.mem x X) :
    Maps M M.omega X (repeatGraph M x) :=
  maps_of_graph (repeatGraph_spec x) (fun _ _ => h)

theorem repeatGraph_read (x : M.obj) (n : N M) :
    read M (repeatGraph M x) n.v = x := at_read (repeatGraph_spec x) n.ok

theorem repeat_rows {μ W : M.obj} (u : Ultra M (Deg M) W)
    (p : BorelProbability M μ) (r : RowRepresentsDegreeLaw M μ W) :
    GenuineRepresentingRows M (repeatGraph M μ) (repeatGraph M W) := by
  refine ⟨repeatGraph_maps ((mapSpace_spec _ _ _).mpr p.1),repeatGraph_maps
    ((M.power_spec _ _).mpr (fun _ h => (M.power_spec _ _).mpr (u.sub h))),fun n => ?_⟩
  rw [repeatGraph_read,repeatGraph_read]
  exact ⟨p,u,r⟩

def powerLaw (M : Model.{u}) (μ : M.obj) :=
  ActualDegreeFull M (repeatGraph M μ)

theorem powerLaw_unique {μ ν W : M.obj} (ad : AD M) (w : Ultra M (Deg M) W)
    (p : BorelProbability M μ) (r : RowRepresentsDegreeLaw M μ W)
    (q : BorelProbability M ν) (s : RowRepresentsDegreeLaw M ν W) :
    powerLaw M μ = powerLaw M ν :=
  actual_degree_full_roster_independent ad (repeat_rows w p r) (repeat_rows w q s)

/-- Projection from the original product carrier to its zeroth degree. -/
def firstGraph (M : Model.{u}) :=
  InternalGraph M (Arrays M M.omega) (fun x => read M x (0 : N M).v)

theorem firstGraph_spec (M : Model.{u}) :
    GraphOn M (Arrays M M.omega) (firstGraph M) (fun x => read M x (0 : N M).v) :=
  internal_graph_spec ((V.root M).rd (V.const _))

theorem firstGraph_maps (M : Model.{u}) :
    Maps M (Arrays M M.omega) (Deg M) (firstGraph M) :=
  maps_of_graph (firstGraph_spec M) (fun _ h => ((arrays_spec _ _).mp h).2 _ (0 : N M).ok)

/-- The first-coordinate marginal of any internally represented sequence
follows from the ordered successor law between stages 0 and 1. -/
theorem firstGraph_pushes {laws W : M.obj} (ad : AD M)
    (r : GenuineRepresentingRows M laws W) :
    Pushes M (Arrays M M.omega) (ActualDegreeFull M laws)
      (Deg M) (read M W (0 : N M).v) (firstGraph M) := by
  obtain ⟨Q,q,_,u,a,_⟩ := printed_determination_by_finite_marginals_8_6_1 ad r
  have q₀ := q.2.2.1 0
  have q₁ := q.2.2.1 (S 0)
  have w := q.2.2.2.1 0
  have h := prefixRestriction_map (nat_sub_omega (S (0 : N M)))
  intro A hA
  let P := fun x => M.mem (read M x (0 : N M).v) A
  have d : D (base M) P := ((V.root M).rd (V.const _)).mem (V.const A)
  have last : Big M (read M Q (S (0 : N M)).v) P ↔ M.mem A (read M W (0 : N M).v) := by
    rw [extended_test q₀ w q₁ (q.2.2.2.2.1 0) d,← w.big_iff hA]
    have ev (p y : M.obj) : P (Iteration.Append M 0 p y) ↔ M.mem y A := by
      unfold P
      rw [at_read (append_graph _ _ _) (IU823FO.next (0 : N M)),AppValue,ite_eq_left rfl]
    constructor
    · intro b
      obtain ⟨p,_,hp⟩ := q₀.witness b
      exact w.mono hp (fun y _ => (ev p y).mp)
    · intro b
      exact ⟨_,q₀.top,fun p _ => w.mono b (fun y _ => (ev p y).mpr)⟩
  rw [push_inv_big u (firstGraph_maps M)]
  refine last.symm.trans ((big_pull u q₁ h.1 (a (S 0)) d).trans ?_)
  apply big_congr u
  intro x hx
  unfold P
  rw [h.2 _ hx, at_read (restrict_graph _ _) (IU823FO.next (0 : N M)),
    at_read (firstGraph_spec M) hx]

theorem powerLaw_first {μ W : M.obj} (ad : AD M) (w : Ultra M (Deg M) W)
    (p : BorelProbability M μ) (r : RowRepresentsDegreeLaw M μ W) :
    Pushes M (Arrays M M.omega) (powerLaw M μ) (Deg M) W (firstGraph M) := by
  have h := firstGraph_pushes ad (repeat_rows w p r)
  rw [repeatGraph_read] at h
  exact h

theorem powerLaw_realized {μ W L f : M.obj} (ad : AD M) (l : Ultra M (Deg M) L)
    (m : Martin M L) (w : Ultra M (Deg M) W) (p : BorelProbability M μ)
    (r : RowRepresentsDegreeLaw M μ W) (mf : Maps M (Deg M) (Deg M) f)
    (q : Pushes M (Deg M) L (Deg M) W f) :
    Ultra M (Arrays M M.omega) (powerLaw M μ) ∧
    Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M (repeatGraph M f)) ∧
    Pushes M (Deg M) L (Arrays M M.omega) (powerLaw M μ)
      (FullOutcomeGraph M (repeatGraph M f)) := by
  have bank : WitnessBank M (repeatGraph M f) := repeatGraph_maps ((mapSpace_spec _ _ _).mpr mf)
  apply represented_countable_absorption ad l m bank (repeat_rows w p r)
  intro n
  rw [repeatGraph_read,repeatGraph_read]
  exact q

theorem represented_power_iff {μ W L : M.obj} (ad : AD M) (l : Ultra M (Deg M) L)
    (m : Martin M L) (w : Ultra M (Deg M) W) (p : BorelProbability M μ)
    (r : RowRepresentsDegreeLaw M μ W) :
    Projects M (Deg M) L (Deg M) W ↔
      Projects M (Deg M) L (Arrays M M.omega) (powerLaw M μ) := by
  constructor
  · rintro ⟨f,mf,q⟩
    exact ⟨_,(powerLaw_realized ad l m w p r mf q).2⟩
  · intro h
    exact h.trans ⟨firstGraph M,firstGraph_maps M,powerLaw_first ad w p r⟩

/-- Uniformity follows from representation itself, before any strictness
assumption. Applying the pair map and the reverse clause proves strictness. -/
theorem represented_project_iff_strict {μ W L : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L)
    (w : Ultra M (Deg M) W) (p : BorelProbability M μ) (r : RowRepresentsDegreeLaw M μ W) :
    Projects M (Deg M) L (Deg M) W ↔ Strict M (Deg M) L (Deg M) W := by
  refine ⟨?_,fun h => h.2.1⟩
  rintro ⟨f,mf,q⟩
  obtain ⟨T,t⟩ := tensor_exists w l
  obtain ⟨g,mg,_,e⟩ := pair_projects w l m mf q (uniform_sections_of_representation ad l m p r) t
  exact (represented_absorption_iff ad l m w t p r).mpr
    ⟨tensor_second w l t,⟨g,mg,e⟩⟩

/-- Three order tests for a degree law represented by an arbitrary prescribed
probability. The countable law is the independent product on all events,
and the ordered tensor has the given degree law on its first coordinate. -/
theorem represented_power_chain {μ W L T : M.obj} (ad : AD M) (l : Ultra M (Deg M) L)
    (m : Martin M L) (w : Ultra M (Deg M) W) (t : TensorLaw M (Deg M) (Deg M) W L T)
    (p : BorelProbability M μ) (r : RowRepresentsDegreeLaw M μ W) :
    Ultra M (Arrays M M.omega) (powerLaw M μ) ∧
    (Projects M (Deg M) L (Deg M) W ↔
      Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ∧
    ((Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T) ↔
      Projects M (Deg M) L (Arrays M M.omega) (powerLaw M μ)) := by
  obtain ⟨_,_,_,u,_,_⟩ := printed_determination_by_finite_marginals_8_6_1 ad (repeat_rows w p r)
  have e := (represented_project_iff_strict ad l m w p r).trans
    (represented_absorption_iff ad l m w t p r)
  exact ⟨u,e,e.symm.trans (represented_power_iff ad l m w p r)⟩

end IU862.Native.Bridge
end
