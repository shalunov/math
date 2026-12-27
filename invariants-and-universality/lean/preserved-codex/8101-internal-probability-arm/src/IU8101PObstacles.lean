import IU8101PBranch
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E μ ν W O Z B : M.obj} {h : N M}

def SmallCylinder (M : Model.{u}) (X Dm E ν Z : M.obj) :=
  (∃ n : N M, ∃ U, M.sub U (Q M X E (initial M n.v)) ∧
    Event (piChart M X Dm (initial M n.v)) (pullQ M X E (initial M n.v) U) ∧
    Z = cylinder M X (initial M n.v) (pullQ M X E (initial M n.v) U)) ∧
  Event (piChart M X Dm M.omega) Z ∧ read M ν Z = M.empty

def FixedSmall (M : Model.{u}) (X Dm E ν : M.obj) (h : N M) (Z : M.obj) :=
  SmallCylinder M X Dm E ν Z ∧ ∀ r, M.mem r (Part M X (initial M h.v)) →
    read M ν (frozen M X (initial M h.v) Z r) = M.empty

def EventuallyErgodic (M : Model.{u}) (X Dm E μ : M.obj) (h : N M) :=
  ∀ i : N M, h ≤ i → RowErgodic M X Dm E μ i

theorem fixed_empty (m : ChartLaw (piChart M X Dm M.omega) ν) (E : M.obj) (h : N M) :
    FixedSmall M X Dm E ν h M.empty := by
  have b (K : M.obj) : Event (piChart M X Dm K) M.empty :=
    open_event (fun _ z => (M.empty_spec _ z).elim) (fun _ z => (M.empty_spec _ z).elim)
  have l : pullQ M X E (initial M h.v) M.empty = M.empty :=
    M.ext _ _ fun y => (pullQ_spec _ _ _ _ _).trans
      (iff_of_false (fun w => M.empty_spec _ w.2) (M.empty_spec _))
  refine ⟨⟨⟨h,M.empty,fun _ z => (M.empty_spec _ z).elim,by rw [l];exact b _,?_⟩,b _,m.empty⟩,?_⟩
  · rw [l]
    exact M.ext _ _ fun y => (iff_of_false (M.empty_spec _) (fun w =>
      M.empty_spec _ ((back_spec (rest_internal _ _) _ _ _).mp w).2))
  intro r _
  have q : frozen M X (initial M h.v) M.empty r = M.empty :=
    M.ext _ _ fun y => (frozen_spec _ _ _ _ _).trans
      (iff_of_false (fun w => M.empty_spec _ w.2) (M.empty_spec _))
  rw [q,m.empty]

def stepOK (M : Model.{u}) (X Dm E ν W O t : M.obj) (i j : N M) :=
  Pass M X E (initial M i.v) (initial M j.v)
    (candidates M X Dm ν W O i j) (nextTest M X Dm ν W (read M O i.v) j) (rest M (initial M j.v) t)

theorem passDef (X E : M.obj) {I K B T t : Γ → M.obj} (a : V A I) (k : V A K)
    (b : V A B) (v : V A T) (w : V A t) : D A (fun z => Pass M X E (I z) (K z) (B z) (T z) (t z)) := by
  unfold Pass
  repeat' first | with_reducible apply qV | with_reducible apply restV | with_reducible apply partV | fo2

theorem stepDef (X Dm E ν : M.obj) {W O t : Γ → M.obj} {i j : Γ → N M}
    (w : V A W) (o : V A O) (u : V A t) (n : Num A i) (k : Num A j) :
    D A (fun z => stepOK M X Dm E ν (W z) (O z) (t z) (i z) (j z)) := by
  have d := vNextTest X Dm ν w (o.rd n.v) k
  have b := prefixV k.v
  exact passDef X E (prefixV n.v) b (vGood X ν (prefixV n.v) (vCylinder X b d)) d (restV b u)

def obstacle (M : Model.{u}) (X Dm E ν W O : M.obj) (h i j : N M) :=
  Chart.part M (Part M X M.omega) fun y => h ≤ i ∧ i < j ∧
    ¬ stepOK M X Dm E ν W O (q M X E M.omega y) i j

theorem vObstacle (X Dm E ν : M.obj) (h : N M) {W O : Γ → M.obj} {i j : Γ → N M}
    (w : V A W) (o : V A O) (n : Num A i) (k : Num A j) :
    V A (fun z => obstacle M X Dm E ν (W z) (O z) h (i z) (j z)) := by
  apply vPart (V.const _)
  exact ((Num.const h).le n.up.up).and ((n.up.up.lt k.up.up).and
    (stepDef X Dm E ν w.up.up o.up.up (qV (V.const _) (V.const _) (V.const _) (V.last _))
      n.up.up k.up.up).neg)

theorem obstacle_spec (X Dm E ν W O : M.obj) (h i j : N M) (z : M.obj) :
    M.mem z (obstacle M X Dm E ν W O h i j) ↔ M.mem z (Part M X M.omega) ∧ h ≤ i ∧ i < j ∧
      ¬ stepOK M X Dm E ν W O (q M X E M.omega z) i j :=
  Chart.part_spec (((Num.const _).le (Num.const _)).and (((Num.const _).lt (Num.const _)).and
    (stepDef X Dm E ν (V.const _) (V.const _) (qV (V.const _) (V.const _) (V.const _) (V.root M))
      (Num.const _) (Num.const _)).neg)) _

theorem obstacle_small (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (erg : EventuallyErgodic M X Dm E μ h) (w : Delta M X Dm W O) (i j : N M) :
    FixedSmall M X Dm E ν h (obstacle M X Dm E ν W O h i j) := by
  by_cases d : h ≤ i ∧ i < j
  case neg =>
    have e := M.ext (obstacle M X Dm E ν W O h i j) M.empty fun z =>
      (obstacle_spec _ _ _ _ _ _ _ _ _ _).trans (iff_of_false
        (fun b => d ⟨b.2.1,b.2.2.1⟩) (M.empty_spec _))
    rw [e]
    exact fixed_empty m.1 E h
  obtain ⟨U,u,l,b,t,v,f⟩ := probability_continuation ad c s m w.1 (read M O i.v) i j d.2
    (fun k y _ => erg k (ll d.1 y))
  have eq : obstacle M X Dm E ν W O h i j = cylinder M X (initial M j.v)
      (pullQ M X E (initial M j.v) U) := by
    apply M.ext
    intro z
    rw [obstacle_spec,cylinder,back_spec (rest_internal _ _),pullQ_spec]
    apply and_congr_right
    intro hz
    have r := rest_mem (prefix_sub j) hz
    rw [and_iff_right r,l _ (q_mem r),q_rest (prefix_sub j),and_iff_right d.1,and_iff_right d.2]
    rfl
  rw [eq]
  exact ⟨⟨⟨j,U,u,b,rfl⟩,t,v⟩,f _ (prefix_mono d.1)⟩

end IU8101.FO.Probability
