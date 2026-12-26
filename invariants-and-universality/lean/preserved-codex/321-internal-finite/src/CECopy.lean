import CEGroupoid
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- An entry is a subset of ω or the distinguished blank {ω}. -/
def blank (M : Model.{u}) := M.pair M.omega M.omega
def Tape (M : Model.{u}) (t : M.obj) :=
  t = graph M M.omega (read M t) ∧ ∀ i : N M,
    M.sub (read M t i.v) M.omega ∨ read M t i.v = blank M
def Names (M : Model.{u}) (t a : M.obj) :=
  Tape M t ∧ ∀ z, M.mem z a ↔ M.sub z M.omega ∧ ∃ i : N M, read M t i.v = z

theorem name_exists (h : Listed M a) : ∃ t, Names M t a := by
  obtain ⟨_,L,h⟩ := h
  let pickEntry := fun i => if M.sub (read M L i) M.omega then read M L i else blank M
  have d : V (base M) pickEntry := by unfold pickEntry; ob
  refine ⟨_,⟨graph_canon M.omega d,?_⟩,?_⟩
  · intro i; rw [read_graph d i.ok]
    unfold pickEntry; split
    · exact .inl (by assumption)
    · exact .inr rfl
  intro z; rw [h]
  apply and_congr_right; intro hz
  apply exists_congr; intro i
  rw [read_graph d i.ok]; unfold pickEntry
  split
  · rfl
  next e =>
    exact iff_of_false (fun k => e (k.symm ▸ hz)) (fun k => real_blank M (show M.sub (blank M) M.omega from k.symm ▸ hz))

theorem names_listed {t : M.obj} (h : Names M t a) : Listed M a :=
  ⟨fun z hz => (M.power_spec _ _).mpr ((h.2 z).mp hz).1,t,h.2⟩

def tapes (M : Model.{u}) :=
  cut M (M.power (prod M M.omega (add M (M.power M.omega) (blank M)))) (Tape M)
theorem mem_tapes (x : M.obj) : M.mem x (tapes M) ↔ Tape M x := by
  rw [tapes,mem_cut _ (by unfold Tape; qo)]
  refine ⟨And.right,fun h => ⟨(M.power_spec _ _).mpr ?_,h⟩⟩
  intro z hz; rw [h.1,graph,mem_img _ (by qo)] at hz
  obtain ⟨i,hi,rfl⟩ := hz
  exact (at_prod _ _ _ _).mpr ⟨hi,(mem_add _ _ _).mpr
    ((h.2 ⟨i,hi⟩).imp_left ((M.power_spec _ _).mpr))⟩

/-- Coordinate generators in the actual space of enumerations with blanks. -/
def basic (M : Model.{u}) (i : N M) (j : Option (N M)) (t : M.obj) :=
  match j with
  | none => read M t i.v = blank M
  | some k => M.sub (read M t i.v) M.omega ∧ M.mem k.v (read M t i.v)
def Sigma (M : Model.{u}) (U : M.obj) :=
  M.sub U (M.power (tapes M)) ∧ M.mem M.empty U ∧
  (∀ a, M.mem a U → ∃ b, M.mem b U ∧ ∀ x, M.mem x b ↔ Tape M x ∧ ¬ M.mem x a) ∧
  (∀ f, (∀ i : N M, M.mem (read M f i.v) U) →
    ∃ b, M.mem b U ∧ ∀ x, M.mem x b ↔ ∃ i : N M, M.mem x (read M f i.v)) ∧
  ∀ i j, ∃ a, M.mem a U ∧ ∀ x, M.mem x a ↔ Tape M x ∧ basic M i j x

def BorelLift (M : Model.{u}) (e f : M.obj) :=
  (∀ t a, Names M t a → Names M (read M f t) (read M e a)) ∧
  (∀ U, Sigma M U → ∀ i j, ∃ a, M.mem a U ∧
     ∀ x, M.mem x a ↔ Tape M x ∧ basic M i j (read M f x))

structure Copy (M : Model.{u}) (e : M.obj) : Prop where
  maps : ∀ a, Listed M a → Listed M (read M e a) ∧ Endless M (read M e a)
  injective : ∀ x y, Listed M x → Listed M y → read M e x = read M e y → x = y
  borel : ∃ f, BorelLift M e f
  preserves : ∀ (n m : N M) w v, Tuple M n.v w → Tuple M m.v v →
    joint M n.v m.v (liftTuple M e n.v w) (liftTuple M e m.v v) = joint M n.v m.v w v

/-- This is the only input requested from the ordinal part of §3.1.1.
The families take values 0 and 1. Repeated positions and zero arities
are handled by the consumer, without separate copies. -/
def OrdinalProjection (M : Model.{u}) :=
  ∀ I r d c, Well M I r → Binary M I d c →
  ∃ e, Copy M e ∧ ∀ i, M.mem i I → read M d i ≠ M.empty →
    let D := read M d i
    ∀ t t', Tuple M D t → Tuple M D t' → Distinct M D t → Distinct M D t' →
      shape M D t = shape M D t' →
      read M (read M c i) (liftTuple M e D t) = read M (read M c i) (liftTuple M e D t')

theorem projected (up : OrdinalProjection M) {I r d c : M.obj}
    (h : Well M I r) (k : Binary M I d c) :
    ∃ e, Copy M e ∧ UniformBinary M I d c e := by
  obtain ⟨e,p,g⟩ := up _ _ _ _ h k
  refine ⟨e,p,?_⟩
  intro i hi
  by_cases hn : read M d i = M.empty
  · intro D t t' _ _ _ _ _
    have eq : liftTuple M e D t = liftTuple M e D t' := by
      apply graph_congr _ (by pf) (by pf)
      intro x hx; exact (M.empty_spec x (hn ▸ hx)).elim
    rw [eq]
  · exact g _ hi hn

theorem common_copy (up : OrdinalProjection M) {T r : M.obj}
    (h : Well M T r) (u F : M.obj) :
    ∃ e, Copy M e ∧ Coherent M T u e F := by
  obtain ⟨e,p,k⟩ := projected up (well_indexed h u) (binaryIndex T u F)
  exact ⟨e,p,mixed p.maps (passIndex k)⟩

end CE321
