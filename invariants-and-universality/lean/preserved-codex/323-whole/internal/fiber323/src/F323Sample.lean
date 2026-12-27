import F323Base
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


def Good (M : Model.{u}) (n U w : M.obj) :=
  w = graph M n (read M w) ∧ ∀ i, M.mem i n → M.mem (read M w i) U

def samples (M : Model.{u}) (n U : M.obj) :=
  cut M (M.power (prod M n U)) (Good M n U)

theorem graphBound (p : Good M n U w) : M.sub w (prod M n U) := by
  intro z hz
  rw [p.1] at hz
  obtain ⟨i,hi,rfl⟩ := (graphs (p:=read M w) (by qo)).mp hz
  exact (mem_prod _ _ _).mpr ⟨_,_,hi,p.2 i hi,rfl⟩

theorem sample : M.mem w (samples M n U) ↔ Good M n U w := by
  unfold samples; rw [mem_cut _ (by unfold Good; qo),M.power_spec]
  exact ⟨And.right,fun h => ⟨graphBound h,h⟩⟩

theorem sampleCount (s : Small M n) (c : IU323.Count M U) : IU323.Count M (samples M n U) := by
  apply inductionSet (p:=fun b => IU323.Count M (samples M b U)) _ s _ _
  · unfold IU323.Count samples Good; qo
  · apply cnt
    apply (small_empty M).power.down
    intro w hw; apply (M.power_spec _ _).mpr; intro z hz
    obtain ⟨_,_,e,_⟩ := (mem_prod _ _ _).mp (graphBound (sample.mp hw) z hz)
    exact (M.empty_spec _ e).elim
  intro b i _ _ ih
  apply IU323.countPair (F:=fun r x => add M r (M.ordered i x)) (by intros; qo) ih c
  intro z hz
  obtain ⟨h,k⟩ := sample.mp hz
  have d : V (base M) (read M z) := by qo
  refine ⟨graph M b (read M z),read M z i,sample.mpr ⟨graph_canon _ d,?_⟩,k _ (memSelf _ _),?_⟩
  · intro j hj; rw [read_graph d hj]; exact k j (addsub _ _ _ hj)
  apply M.ext; intro t
  rw [mem_add,graphs d]
  have l : M.mem t z ↔ ∃ j, M.mem j (add M b i) ∧ t = M.ordered j (read M z j) :=
    (congrArg (M.mem t) h).to_iff.trans (graphs d)
  rw [l]
  constructor
  · rintro (⟨j,hj,ht⟩|ht)
    · exact ⟨_,addsub _ _ _ hj,ht⟩
    · exact ⟨_,memSelf _ _,ht⟩
  rintro ⟨j,hj,ht⟩
  rcases (mem_add _ _ _).mp hj with p|rfl
  · exact .inl ⟨_,p,ht⟩
  · exact .inr ht

/-- Only finite internal choice, with the choices recorded on a single graph. -/
theorem chooseFinite {p : M.obj → M.obj → Prop}
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} {l r : Δ → M.obj}, V B l → V B r → D B (fun a => p (l a) (r a))) (s : Small M n)
    (h : ∀ i, M.mem i n → ∃ x, M.mem x U ∧ p i x) :
    ∃ w, Good M n U w ∧ ∀ i, M.mem i n → p i (read M w i) := by
  apply inductionSet (p:=fun b => ∃ w, Good M b U w ∧ ∀ i, M.mem i b → p i (read M w i)) _ s _ _
  · unfold Good; repeat' first | qstep | with_reducible apply d
  · exact ⟨graph M M.empty id,⟨graph_canon _ (V.root M),fun i h => (M.empty_spec i h).elim⟩,
      fun i h => (M.empty_spec i h).elim⟩
  rintro b i _ hi ⟨w,hw,k⟩
  obtain ⟨x,hx,tx⟩ := h i hi
  let q := fun j => if j = i then x else read M w j
  have dq : V (base M) q := by unfold q; qo
  have ok (j : M.obj) (hj : M.mem j (add M b i)) :
      M.mem (read M (graph M (add M b i) q) j) U ∧ p j (read M (graph M (add M b i) q) j) := by
    rw [read_graph dq hj]; unfold q
    split
    · subst j; exact ⟨hx,tx⟩
    · have m := ((mem_add _ _ _).mp hj).resolve_right (by assumption)
      exact ⟨hw.2 _ m,k _ m⟩
  exact ⟨_,⟨graph_canon _ dq,fun j hj => (ok j hj).1⟩,fun j hj => (ok j hj).2⟩

def scan (M : Model.{u}) (n w : M.obj) :=
  cut M M.omega fun z => M.mem (lo (asN M z)).v n ∧
    M.mem (hi (asN M z)).v (read M w (lo (asN M z)).v)

theorem dscan (p : V A f) (q : V A g) : V A (fun x => scan M (f x) (g x)) := by
  unfold scan; apply dcut (V.const _); fd

theorem scanC (n w : M.obj) : M.mem (scan M n w) (IU323.C M) := by
  apply (M.power_spec _ _).mpr; intro z h
  rw [scan,mem_cut _ (by fd)] at h; exact h.1

theorem scanInj (s : M.sub n M.omega) (p : Good M n (IU323.C M) w)
    (q : Good M n (IU323.C M) v) (h : scan M n w = scan M n v) : w = v := by
  apply canonical p.1 q.1; intro i hi
  apply IU323.realExt (p.2 i hi) (q.2 i hi); intro j
  let m : N M := ⟨i,s _ hi⟩
  have r (w : M.obj) : M.mem (cp m j).v (scan M n w) ↔ M.mem j.v (read M w i) := by
    rw [scan,mem_cut _ (by fd),asN_v,lo_cp,hi_cp]
    exact ⟨fun t => t.2.2,fun t => ⟨(cp m j).ok,hi,t⟩⟩
  rw [← r,h,r]

end Fiber323
