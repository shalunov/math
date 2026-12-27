import IU8101PLimits
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ G E F A₀ c : M.obj}

def portion (M : Model.{u}) (X I H E : M.obj) := TapeMeet M (cylinder M X I H) E

theorem portion_spec (X I H E x : M.obj) :
    M.mem x (portion M X I H E) ↔
      (M.mem x (Part M X M.omega) ∧ M.mem (rest M I x) H) ∧ M.mem x E := by
  rw [portion,tapeMeet_spec,cylinder,back_spec (rest_internal _ _)]

theorem portion_event (a : M.sub I M.omega) (h : Event (piChart M X Dm I) A₀)
    (e : Event (piChart M X Dm M.omega) E) : Event (piChart M X Dm M.omega) (portion M X I A₀ E) :=
  event_meet (cylinder_event a h) e

theorem vPortion (X I : M.obj) {E H : Γ → M.obj} (b : V A H) (e : V A E) :
    V A (fun t => portion M X I (H t) (E t)) :=
  vTapeMeet (backV (rest_internal _ _) _ b) e

def LayerBound (M : Model.{u}) (X Dm I J ν ξ ζ E : M.obj) :=
  ∀ H, Event (piChart M X Dm I) H → ∀ c, M.mem c (NumberCuts M) →
    (∀ x, M.mem x H → M.sub c (mass M X I J ζ E x)) →
    M.sub (CutMul M (read M ξ H) c) (read M ν (portion M X I H E))

theorem eventD (X Dm I : M.obj) {H : Γ → M.obj} (v : V A H) :
    D A (fun t => Event (piChart M X Dm I) (H t)) := by
  apply D.and
  · apply D.all
    exact ((V.last _).mem v.up).imp ((V.last _).mem (V.const _))
  exact piBorelD X Dm (P:=fun z x => M.mem x (H z)) (V.const _) ((V.last _).mem v.up.up.up)

theorem layerD (X Dm I J ν ξ ζ : M.obj) {E : Γ → M.obj} (e : V A E) :
    D A (fun t => LayerBound M X Dm I J ν ξ ζ (E t)) := by
  apply D.all
  have b := V.last A
  apply D.imp (eventD X Dm I b)
  apply D.all
  have c := V.last A.up
  apply D.imp (c.mem (V.const _))
  apply D.imp
  · apply D.all
    have x := V.last A.up.up
    apply D.imp (x.mem b.up.up)
    apply D.all
    exact ((V.last _).mem c.up.up).imp ((V.last _).mem (vMass _ _ _ _ e.up.up.up.up x.up))
  apply D.all
  exact ((V.last _).mem (vCutOp true ((V.const ξ).rd b.up.up) c.up)).imp
    ((V.last _).mem ((V.const ν).rd (vPortion X I b.up.up e.up.up.up)))

theorem layer_down (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (g : ∀ i : N M, Event (piChart M X Dm M.omega) (read M G i.v))
    (e : Event (piChart M X Dm M.omega) E) (j : DownLimit M G E)
    (k : ∀ i : N M, LayerBound M X Dm I J ν ξ ζ (read M G i.v)) :
    LayerBound M X Dm I J ν ξ ζ E := by
  intro B b c q l
  let H := tab M M.omega fun i => portion M X I B (read M G i)
  have r (i : N M) : read M H i.v = portion M X I B (read M G i.v) :=
    (tab_spec M.omega (vPortion X I (V.const B) ((V.const G).rd (V.root M)))).2 _ i.ok
  have d (i : N M) : Event (piChart M X Dm M.omega) (read M H i.v) := by
    rw [r];exact portion_event a.1 b (g i)
  have v : DownLimit M H (portion M X I B E) := by
    constructor
    · intro i i' u z
      rw [r,r,portion_spec,portion_spec]
      exact fun m' => ⟨m'.1,j.1 i i' u _ m'.2⟩
    intro x
    rw [portion_spec,j.2]
    simp only [r,portion_spec]
    exact ⟨fun y i => ⟨y.1,y.2 i⟩,fun y => ⟨(y 0).1,fun i => (y i).2⟩⟩
  apply (pi_limits ad p s (fun _ y => y) m d (portion_event a.1 b e)).2 v _
    (cutMul_mem (h.1.cuts _ b) q)
  intro i
  rw [r]
  apply k i _ b _ q
  intro x hx y hy
  apply pi_mono p (tail_sub a) t.1 (section_event p a e (b.1 _ hx)) (section_event p a (g i) (b.1 _ hx))
    _ y (l x hx y hy)
  intro z
  rw [section_spec,section_spec,j.2]
  exact fun u => ⟨u.1,u.2 i⟩

theorem section_up (X I J x : M.obj) (j : UpLimit M G E) :
    UpLimit M (sectionRoster M X I J G x) (sectionAt M X I J E x) := by
  have r := (sectionRoster_spec X I J G x).2
  constructor
  · intro i l b z
    rw [r,r,section_spec,section_spec]
    exact fun u => ⟨u.1,j.1 i l b _ u.2⟩
  intro y
  rw [section_spec,j.2]
  simp only [r,section_spec]
  exact ⟨fun ⟨u,i,h⟩ => ⟨i,u,h⟩,fun ⟨i,u,h⟩ => ⟨u,i,h⟩⟩

theorem mass_up (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ) (a : Split M I J)
    (t : ProductLaw M X Dm μ J ζ)
    (g : ∀ i : N M, Event (piChart M X Dm M.omega) (read M G i.v))
    (e : Event (piChart M X Dm M.omega) E) (j : UpLimit M G E) {x : M.obj}
    (b : M.mem x (Part M X I)) (y : M.obj) :
    M.mem y (mass M X I J ζ E x) ↔ ∃ i : N M, M.mem y (mass M X I J ζ (read M G i.v) x) := by
  have r := (sectionRoster_spec X I J G x).2
  have u := section_up X I J x j
  have v := (pi_limits ad p s (tail_sub a) t (fun i => by rw [r];exact section_event p a (g i) b)
    (section_event p a e b)).1 u y
  simp only [r] at v
  exact v

def layer (M : Model.{u}) (X I J ζ B E y : M.obj) :=
  Chart.part M B fun x => M.mem y (mass M X I J ζ E x)

theorem layer_spec (X I J ζ B E y x : M.obj) :
    M.mem x (layer M X I J ζ B E y) ↔ M.mem x B ∧ M.mem y (mass M X I J ζ E x) :=
  Chart.part_spec ((V.const _).mem (vMass _ _ _ _ (V.const _) (V.root M))) _

theorem layer_event (p : Codes M X Dm C R) (a : Split M I J) (t : ChartLaw (piChart M X Dm J) ζ)
    (e : Event (piChart M X Dm M.omega) E) (b : Event (piChart M X Dm I) A₀) (i : N M) :
    Event (piChart M X Dm I) (layer M X I J ζ A₀ E i.v) := by
  have u := (test_of_borel (C:=piChart M X Dm I) ((V.root M).mem (V.const A₀)) b.2).and
    ((mass_levels p a t e).atLevel (mass_internal _ _ _ _ _) i)
  exact ⟨fun _ h => b.1 _ ((layer_spec _ _ _ _ _ _ _ _).mp h).1,
    (u.congr (fun _ => (layer_spec _ _ _ _ _ _ _ _).symm)).borel⟩

end IU8101.FO.Probability
