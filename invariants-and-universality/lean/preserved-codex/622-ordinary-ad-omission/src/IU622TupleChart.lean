import IU622OpenTests
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

open IU311Internal
variable {m : N M} {p x y C : M.obj}

def graphAt (M : Model.{u}) (p i : M.obj) := cantor (view M (read M p i))

def former (M : Model.{u}) (m : N M) (p : M.obj) :=
  IU311Internal.tab M m.v (graphAt M p)

theorem vGraphAt (hf : V A f) (hg : V A g) : V A (fun t => graphAt M (f t) (g t)) := by
  unfold graphAt cantor
  exact (RV.view (hf.rd hg)).bit.graph

theorem vFormer (m : N M) (hf : V A f) : V A (fun t => former M m (f t)) := by
  unfold former
  apply vTab (V.const _)
  exact vGraphAt hf.up (V.last _)

theorem former_read (m : N M) (p : M.obj) :
    On M m.v (former M m p) ∧ ∀ i, M.mem i m.v → read M (former M m p) i = graphAt M p i :=
  tab_spec _ (vGraphAt (V.const _) (V.root M))

theorem former_map (hc : CantorDomain M C) (m : N M) (p : M.obj) :
    (native M).Map (former M m p) m.v C := by
  obtain ⟨o,r⟩ := former_read m p
  refine ⟨fun t ht => (o t).mp ht,?_⟩
  intro i hi
  refine ⟨?_,(o _).mpr ⟨i,hi,rfl⟩⟩
  change M.mem (read M (former M m p) i) C
  rw [r i hi]
  exact (hc _).mpr (cantor_ok _)

theorem at_bit (hp : IU311Internal.Fits M (S m).v M.empty p)
    {i : N M} (hi : i < S m) (k : N M) :
    val M (graphAt M p i.v) k = dot M p i k := by
  obtain ⟨a,h⟩ := (real_iff _ _).mp (hp.1.2 _ hi)
  unfold graphAt dot
  rw [h,view_eq,(cantor_graph _).fun_eq]
  rfl

theorem box_rect (hp : IU311Internal.Fits M (S m).v M.empty p) (w : N M) :
    Box M (S m) p w ↔ Rect M m (former M m p) (graphAt M p m.v) w := by
  constructor
  · intro b
    constructor
    · intro i hi k hk
      rw [(former_read m p).2 _ hi, at_bit hp (ltS.mpr (.inr hi))]
      exact b i (ltS.mpr (.inr hi)) k hk
    · intro k hk
      rw [at_bit hp (next _)]
      exact b m (next m) k hk
  · rintro ⟨front,last⟩ i hi k hk
    rw [← at_bit hp hi]
    rcases ltS.mp hi with rfl|h
    · exact last k hk
    · rw [← (former_read m p).2 i.v h]
      exact front _ h k hk

theorem real_v (hf : V A f) : V A (fun t => (realOf M (f t)).v) := by
  unfold realOf
  apply RV.v
  apply FnV.tape
  unfold FnV; fo

/-- A tuple graph and its last coordinate determine one genuine internal
board of reals. In particular when m=0 the first graph is empty. -/
theorem tuple_board (hc : CantorDomain M C) (hx : (native M).Map x m.v C)
    (hy : M.mem y C) :
    ∃ p, IU311Internal.Fits M (S m).v M.empty p ∧ former M m p = x ∧ graphAt M p m.v = y := by
  let valAt := fun i => if M.mem i m.v then read M x i else y
  obtain ⟨p,o,e⟩ := map_exists (S m).v (f:=fun i => (realOf M (valAt i)).v)
    (by apply real_v; unfold valAt; apply V.ite <;> fo)
  have eq (i) (hi : M.mem i (S m).v) : graphAt M p i = valAt i := by
    have inC : M.mem (valAt i) C := by
      unfold valAt
      split
      · exact (hx.2 _ (by assumption)).1
      · exact hy
    unfold graphAt
    rw [e _ hi,view_eq,cantor_real ((hc _).mp inC)]
  refine ⟨p,⟨⟨o,?_⟩,empty_sub _⟩,?_,?_⟩
  · intro i hi
    exact (real_iff _ _).mpr ⟨_,e i hi⟩
  · have u : On M m.v x := by
      intro t
      refine ⟨hx.1 _,?_⟩
      rintro ⟨i,hi,rfl⟩
      exact (hx.2 _ hi).2
    apply On.ext (former_read m p).1 u
    intro i hi
    rw [(former_read m p).2 i hi,eq _ ((IU622.mem_succ (zf M) _ _).mpr (.inl hi))]
    exact ite_eq_left hi
  · rw [eq _ (next m)]
    exact ite_eq_right (no_self M m.v)

end IU622Join
