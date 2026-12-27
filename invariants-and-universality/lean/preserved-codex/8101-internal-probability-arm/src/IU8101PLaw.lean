import IU8101ADPrefix
import IU8111Borel
import IU862LawCode
import IU862NativeArbitraryRowContinuity
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

def Event (B : Chart M) (E : M.obj) := M.sub E B.box ∧ B.Borel (B.test E)
def Joins (M : Model.{u}) (G E : M.obj) :=
  ∀ x, M.mem x E ↔ ∃ i : N M, M.mem x (read M G i.v)

structure Law (M : Model.{u}) (X : M.obj) (D : M.obj → Prop) (μ : M.obj) : Prop where
  graph : ∀ t, M.mem t μ ↔ ∃ E, D E ∧ t = M.ordered E (read M μ E)
  cuts : ∀ E, D E → M.mem (read M μ E) (NumberCuts M)
  empty : read M μ M.empty = M.empty
  one : read M μ X = CutOne M
  sum : ∀ G E, On M M.omega G → (∀ i : N M, D (read M G i.v)) → D E →
    DisjointRoster M G → Joins M G E → read M μ E = CountableCutSum M (Values M μ G)

def ChartLaw (B : Chart M) (μ : M.obj) := Law M B.box (Event B) μ
def Native (M : Model.{u}) (E : M.obj) := M.mem E (ActualBorel M)

theorem native_event {E : M.obj} (h : Native M E) : M.sub E (IU882.C M) :=
  ((actualBorel_spec _).mp h).1

theorem roster_joins {G : M.obj} (g : IU882.Maps M M.omega (ActualBorel M) G) :
    Joins M G (RosterUnion M G) := by
  intro x
  exact (rosterUnion_spec _ x).trans ⟨And.right,fun ⟨i,h⟩ =>
    ⟨native_event (g.2 _ i.ok) _ h,i,h⟩⟩

theorem native_law {μ : M.obj} : Law M (IU882.C M) (Native M) μ ↔ BorelProbability M μ := by
  constructor
  · intro p
    exact ⟨⟨p.graph,p.cuts⟩,p.empty,p.one,fun G g d =>
      p.sum G _ g.1 (fun i => g.2 _ i.ok) ((actualBorel_sigma M).2.2.2 G g) d (roster_joins g)⟩
  intro p
  refine ⟨p.1.1,p.1.2,p.2.1,p.2.2.1,?_⟩
  intro G E g a _ d e
  have t : IU882.Maps M M.omega (ActualBorel M) G := ⟨g,fun i k => a ⟨i,k⟩⟩
  have q := M.ext E _ fun x => (e x).trans (roster_joins t x).symm
  rw [q]
  exact p.2.2.2 G t d

theorem vTab {I : Γ → M.obj} {f : Γ → M.obj → M.obj}
    (h : V A I) (v : V A.up.up.up (fun z => f z.1.1.1 z.2)) :
    V A (fun z => tab M (I z) (f z)) := by
  unfold tab
  apply V.pick (V.const _)
  apply D.all
  apply D.iff ((V.last _).mem (V.last _).up)
  apply D.ex
  exact ((V.last _).mem h.up.up.up).and ((V.last _).up.eq ((V.last _).ord v))

theorem vPart {I : Γ → M.obj} {p : Γ → M.obj → Prop}
    (h : V A I) (v : D A.up.up (fun z => p z.1.1 z.2)) :
    V A (fun z => Chart.part M (I z) (p z)) := by
  unfold Chart.part
  apply V.pick (V.const _)
  apply D.all
  exact ((V.last _).mem (V.last _).up).iff (((V.last _).mem h.up.up).and v)

def back (M : Model.{u}) (X : M.obj) (f : M.obj → M.obj) (E : M.obj) :=
  Chart.part M X fun x => M.mem (f x) E

def Internal (M : Model.{u}) (f : M.obj → M.obj) :=
  ∀ {Δ : Type u} {B : Ctx M Δ} {x : Δ → M.obj}, V B x → V B (fun z => f (x z))

variable {f : M.obj → M.obj} {X Y μ ν : M.obj}
theorem back_spec (v : Internal M f) (X E x : M.obj) :
    M.mem x (back M X f E) ↔ M.mem x X ∧ M.mem (f x) E :=
  Chart.part_spec ((v (V.root M)).mem (V.const E)) x

theorem backV (v : Internal M f) (X : M.obj) {E : Γ → M.obj} (e : V A E) :
    V A (fun z => back M X f (E z)) :=
  vPart (V.const X) ((v (V.last _)).mem e.up.up)

def push (M : Model.{u}) (X B μ : M.obj) (f : M.obj → M.obj) :=
  tab M B (fun E => read M μ (back M X f E))

theorem push_spec (v : Internal M f) (X B μ : M.obj) :
    On M B (push M X B μ f) ∧
    ∀ E, M.mem E B → read M (push M X B μ f) E = read M μ (back M X f E) :=
  tab_spec _ ((V.const μ).rd (backV v X (V.root M)))

theorem values_congr {G H : M.obj} (h : ∀ i : N M,
    read M μ (read M G i.v) = read M ν (read M H i.v)) : Values M μ G = Values M ν H := by
  apply graphOn_eq (internal_graph_spec ((V.const μ).rd ((V.const G).rd (V.root M))))
    (internal_graph_spec ((V.const ν).rd ((V.const H).rd (V.root M))))
  exact fun i hi => h ⟨i,hi⟩

theorem push_law {D : M.obj → Prop} {B : M.obj} (p : Law M X D μ)
    (z : M.mem M.empty B) (t : M.mem Y B) (v : Internal M f)
    (s : ∀ x, M.mem x X → M.mem (f x) Y)
    (a : ∀ E, M.mem E B → D (back M X f E)) :
    Law M Y (fun E => M.mem E B) (push M X B μ f) := by
  obtain ⟨g,r⟩ := push_spec v X B μ
  refine ⟨g,fun E h => by rw [r E h]; exact p.cuts _ (a _ h),?_,?_,?_⟩
  · have e : back M X f M.empty = M.empty := M.ext _ _ fun x =>
      (back_spec v _ _ _).trans (iff_of_false (fun h => M.empty_spec _ h.2) (M.empty_spec x))
    rw [r _ z,e,p.empty]
  · have e : back M X f Y = X := M.ext _ _ fun x =>
      (back_spec v _ _ _).trans ⟨And.left,fun h => ⟨h,s x h⟩⟩
    rw [r _ t,e,p.one]
  intro G E _ d b dis u
  let H := tab M M.omega (fun i => back M X f (read M G i))
  have k : On M M.omega H ∧ ∀ i, M.mem i M.omega →
      read M H i = back M X f (read M G i) :=
    tab_spec _ (backV v X ((V.const G).rd (V.root M)))
  rw [r _ b, p.sum H _ k.1 (fun i => by rw [k.2 _ i.ok]; exact a _ (d i)) (a _ b)]
  · apply congrArg
    exact values_congr fun i => by rw [k.2 _ i.ok,r _ (d i)]
  · intro i j l x e
    rw [k.2 _ i.ok,k.2 _ j.ok,back_spec v,back_spec v] at e
    exact dis i j l _ ⟨e.1.2,e.2.2⟩
  intro x
  rw [back_spec v,u]
  exact ⟨fun ⟨h,i,m⟩ => ⟨i,by rw [k.2 _ i.ok,back_spec v];exact ⟨h,m⟩⟩,
    fun ⟨i,m⟩ => by rw [k.2 _ i.ok,back_spec v] at m; exact ⟨m.1,i,m.2⟩⟩

end IU8101.FO.Probability
