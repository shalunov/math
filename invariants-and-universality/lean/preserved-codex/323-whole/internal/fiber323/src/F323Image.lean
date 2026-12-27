import F323Cases
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


variable {o : Bool} {L : M.obj}

def liftArg (M : Model.{u}) (o : Bool) (n e x : M.obj) :=
  if o then liftTuple M e n x else img M x (read M e)

theorem dLift (o : Bool) (n e : M.obj) : V (base M) (liftArg M o n e) := by
  cases o
  · change V _ (fun x => img M x (read M e)); qo
  · change V _ (liftTuple M e n); unfold liftTuple; qo

theorem liftRepr (o : Bool) (n e w : M.obj) :
    liftArg M o n e (repr M o n w) = repr M o n (liftTuple M e n w) := by
  cases o
  · change img M (rows M n w) (read M e) = rows M n (liftTuple M e n w)
    apply M.ext; intro a
    rw [mem_img _ (f:=read M e) (by qo),memRows]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨i,hi,rfl⟩ := memRows.mp hb
      exact ⟨_,hi,(lift_read _ _ _ hi).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,memRows.mpr ⟨i,hi,rfl⟩,lift_read _ _ _ hi⟩
  · rfl

theorem liftValid (c : Copy M e) (p : Valid M n w) :
    Valid M n (liftTuple M e n w) ∧ ∀ i, M.mem i n →
      M.mem (read M (liftTuple M e n w) i) (IU323.X M) := by
  have l := lift_full c.maps n w p.1
  refine ⟨⟨l.1,?_⟩,fun i hi => toX.mpr ⟨l.1.2 _ hi,l.2 _ hi⟩⟩
  intro i j hi hj eq
  rw [lift_read _ _ _ hi,lift_read _ _ _ hj] at eq
  exact p.2 _ _ hi hj (c.injective _ _ (p.1.2 _ hi) (p.1.2 _ hj) eq)

theorem liftReflect (c : Copy M e) (p : Valid M n w) (q : Valid M n v)
    (eq : repr M o n (liftTuple M e n w) = repr M o n (liftTuple M e n v)) :
    repr M o n w = repr M o n v := by
  have sub {w v : M.obj} (p : Valid M n w) (q : Valid M n v)
      (eq : repr M o n (liftTuple M e n w) = repr M o n (liftTuple M e n v)) :
      M.sub (rows M n w) (rows M n v) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := memRows.mp ha
    obtain ⟨j,hj,k⟩ := matching eq hi
    rw [lift_read _ _ _ hi,lift_read _ _ _ hj] at k
    exact memRows.mpr ⟨j,hj,c.injective _ _ (p.1.2 _ hi) (q.1.2 _ hj) k⟩
  have u := sub p q eq
  have d := sub q p eq.symm
  cases o
  · exact subeq u d
  · change liftTuple M e n w = liftTuple M e n v at eq
    apply canonical p.1.1 q.1.1
    intro i hi
    exact c.injective _ _ (p.1.2 _ hi) (q.1.2 _ hi)
      (by rw [← lift_read e n w hi,eq,lift_read _ _ _ hi])

def actualLevel (M : Model.{u}) (o : Bool) (n e L y : M.obj) :=
  img M (level M o n e L y) (liftArg M o n e)

theorem levelImage (c : Copy M e) (h : IU323.Alternatives M (level M o n e L y)) :
    IU323.Alternatives M (actualLevel M o n e L y) := by
  refine IU323.transport (dLift o n e) ?_ ?_ h
  · intro z; rw [actualLevel,mem_img _ (dLift _ _ _)]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  intro x z hx hz eq
  obtain ⟨w,p,rfl⟩ := (atLevel _ _ _ _ _ _).mp hx
  obtain ⟨v,q,rfl⟩ := (atLevel _ _ _ _ _ _).mp hz
  rw [liftRepr,liftRepr] at eq
  exact liftReflect c p.1 q.1 eq

/-- Pullback of a set-map along the forgetful map on tuple graphs.
No restrictions on the answer type, and no need to sort any row. -/
def unoriented (M : Model.{u}) (n f : M.obj) :=
  graph M (M.power (prod M n (M.power (IU323.C M)))) fun w => read M f (rows M n w)

def ordered (M : Model.{u}) (O t : M.obj) : Bool := decide (M.mem t O)

def dispatch (M : Model.{u}) (u O F t : M.obj) :=
  if M.mem t O then read M F t else unoriented M (ar M u t).v (read M F t)

def mixedMaps (M : Model.{u}) (T u O F : M.obj) :=
  graph M T (dispatch M u O F)

theorem ddispatch (u O F : M.obj) : V (base M) (dispatch M u O F) := by
  unfold dispatch unoriented IU323.C ar rows; qo

theorem evalAt {T u O F : M.obj} (ht : M.mem t T) (p : Tuple M (ar M u t).v w) :
    read M (read M (mixedMaps M T u O F) t) w =
      read M (read M F t) (repr M (ordered M O t) (ar M u t).v w) := by
  rw [mixedMaps,read_graph (ddispatch _ _ _) ht]
  unfold dispatch repr ordered
  by_cases h : M.mem t O
  · simp only [h,decide_true,↓reduceIte]
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
    unfold unoriented
    apply read_graph (by unfold rows; qo)
    exact (M.power_spec _ _).mpr (graphBound ⟨p.1,fun i hi =>
      (M.power_spec _ _).mpr (p.2 _ hi).1⟩)

end Fiber323
