import F323Image
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


variable {o : Bool} {L T u O F : M.obj}

/-- Direct level sets of the original map, with no canonization parameters. -/
def pullback (M : Model.{u}) (o : Bool) (n e f y : M.obj) :=
  img M (cut M (M.power (prod M n (M.power (IU323.C M)))) fun w =>
    Valid M n w ∧ read M f (repr M o n (liftTuple M e n w)) = y) (repr M o n)

def OnCopy (M : Model.{u}) (n e v : M.obj) :=
  Valid M n v ∧ ∀ i, M.mem i n → ∃ a, Listed M a ∧ read M e a = read M v i

def imageFiber (M : Model.{u}) (o : Bool) (n e f y : M.obj) :=
  img M (cut M (M.power (prod M n (IU323.X M))) fun v =>
    OnCopy M n e v ∧ read M f (repr M o n v) = y) (repr M o n)

macro "nativeFO" : tactic => `(tactic| repeat' first | sstep | with_reducible apply dr | with_reducible apply dv)

theorem memPull :
    M.mem z (pullback M o n e L y) ↔ ∃ w, Valid M n w ∧
      read M L (repr M o n (liftTuple M e n w)) = y ∧ z = repr M o n w := by
  unfold pullback
  rw [mem_img _ (dr o (V.const n) (V.root M))]
  apply exists_congr; intro w
  rw [mem_cut _ (by unfold liftTuple; nativeFO),M.power_spec]
  exact ⟨fun h => ⟨h.1.2.1,h.1.2.2,h.2⟩,fun h =>
    ⟨⟨graphBound ⟨h.1.1.1,fun i hi => (M.power_spec _ _).mpr (h.1.1.2 i hi).1⟩,h.1,h.2.1⟩,h.2.2⟩⟩

theorem onCopy (c : Copy M e) (p : Valid M n w) : OnCopy M n e (liftTuple M e n w) :=
  ⟨(liftValid c p).1,fun i hi => ⟨_,p.1.2 i hi,(lift_read _ _ _ hi).symm⟩⟩

theorem fromCopy (c : Copy M e) (h : OnCopy M n e v) :
    ∃ w, Valid M n w ∧ liftTuple M e n w = v := by
  let r := fun i => pick M.empty fun x => Listed M x ∧ read M e x = read M v i
  have d : V (base M) r := by unfold r; apply V.pick (V.const _); unfold Listed; qo
  have k (i : M.obj) (hi : M.mem i n) :
      Listed M (read M (graph M n r) i) ∧ read M e (read M (graph M n r) i) = read M v i := by
    rw [read_graph d hi]
    obtain ⟨x,hx,t⟩ := h.2 i hi
    have j : r i = x := pick_spec ⟨hx,t⟩ fun z hz =>
      c.injective _ _ hz.1 hx (hz.2.trans t.symm)
    rw [j]; exact ⟨hx,t⟩
  refine ⟨graph M n r,⟨⟨graph_canon _ d,fun i hi => (k i hi).1⟩,?_⟩,?_⟩
  · intro i j hi hj eq
    exact h.1.2 _ _ hi hj ((k _ hi).2.symm.trans ((congrArg (read M e) eq).trans (k _ hj).2))
  unfold liftTuple; exact (graph_congr _ (by qo) (by qo) (fun i hi => (k i hi).2)).trans h.1.1.1.symm

theorem memImage (c : Copy M e) :
    M.mem z (imageFiber M o n e L y) ↔ ∃ v, OnCopy M n e v ∧
      read M L (repr M o n v) = y ∧ z = repr M o n v := by
  unfold imageFiber
  rw [mem_img _ (dr o (V.const n) (V.root M))]
  apply exists_congr; intro v
  rw [mem_cut _ (by unfold OnCopy Listed; nativeFO),M.power_spec]
  refine ⟨fun h => ⟨h.1.2.1,h.1.2.2,h.2⟩,fun h => ⟨⟨?_,h.1,h.2.1⟩,h.2.2⟩⟩
  obtain ⟨w,p,rfl⟩ := fromCopy c h.1
  exact graphBound ⟨(liftValid c p).1.1.1,(liftValid c p).2⟩

theorem pull_eq (c : Copy M e) (ht : M.mem t T) (O F y u : M.obj) :
    pullback M (ordered M O t) (ar M u t).v e (read M F t) y =
      level M (ordered M O t) (ar M u t).v e (read M (mixedMaps M T u O F) t) y := by
  apply M.ext; intro z
  rw [memPull,atLevel _ _ _ _ _ _]
  apply exists_congr; intro w
  constructor
  · rintro ⟨p,h,r⟩
    exact ⟨⟨p,(evalAt ht (liftValid c p).1.1).trans h⟩,r⟩
  · rintro ⟨⟨p,h⟩,r⟩
    exact ⟨p,(evalAt ht (liftValid c p).1.1).symm.trans h,r⟩

theorem image_eq (c : Copy M e) (o : Bool) (n f y : M.obj) :
    imageFiber M o n e f y = img M (pullback M o n e f y) (liftArg M o n e) := by
  apply M.ext; intro z
  rw [memImage c,mem_img _ (dLift _ _ _)]
  constructor
  · rintro ⟨v,h,t,rfl⟩
    obtain ⟨w,p,rfl⟩ := fromCopy c h
    exact ⟨_,memPull.mpr ⟨w,p,t,rfl⟩,(liftRepr _ _ _ _).symm⟩
  · rintro ⟨x,h,rfl⟩
    obtain ⟨w,p,t,rfl⟩ := memPull.mp h
    exact ⟨_,onCopy c p,t,liftRepr _ _ _ _⟩

end Fiber323
