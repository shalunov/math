import IU881StoppedTransfer
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}

structure ChildPay (l : N M) (m : Nat) (R : N M → N M → Real M → M.obj) : Prop where
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M},
    Num A i → Num A j → RV A y → V A (fun a => R (i a) (j a) (y a))
  unit : ∀ n c, Level (start l m (S n)) c → UnitRail M (R n c)

def paid (l : N M) (m : Nat) (R : N M → N M → Real M → M.obj) (n : N M) :=
  alongHistory d (R n) (start l m (S n))
def charge (m : Nat) (R : N M → N M → Real M → M.obj) (n a : N M) (z : Real M) :=
  treeSum m a (fun c => CutMul M (raw d m a c z) (R n c z))
def forecast (l : N M) (m : Nat) (R : N M → N M → Real M → M.obj) (n : N M) :=
  alongHistory d (charge d m R n) (start l m n)

theorem ChildPay.child (h : ChildPay l m R₁) (e : Level (start l m n) a) (v : belowWord m a c) :
    UnitRail M (R₁ n c) :=
  h.unit n c (by rw [start_step]; exact leaf_level e v)

theorem paid_process (h : ChildPay l m R₁) : Process M (paid d l m R₁) :=
  ⟨fun i y => h.code i (cylD y (startV l m i.s)) (observationV _ _ y),
    fun k => along_unit d (J:=R₁ k) (fun i y => h.code (Num.const _) i y) _ (h.unit _)⟩

theorem charge_unit (ad : AD M) (h : ChildPay l m R₁) (e : Level (start l m n) a) :
    UnitRail M (charge d m R₁ n a) := by
  refine ⟨tree_rails (J:=fun c z => CutMul M (raw d m a c z) (R₁ n c z))
    (fun c t => ((raw_unit d ad e t).mul (h.child e t)).r),fun z => ?_⟩
  exact tree_expectation_bound (raw_typed d ad e m z) (p₂:=fun c => R₁ n c z)
    (fun c t => (h.child e t).r.cut _) (raw_one d ad e m z) (fun c t => (h.child e t).b z)

theorem chargeV (h : ChildPay l m R₁) (t : Num A i) (u : Num A j) (v : RV A y) :
    V A (fun z => charge d m R₁ (i z) (j z) (y z)) :=
  treeV m u (K:=fun z c => CutMul M (raw d m (j z) c (y z)) (R₁ (i z) c (y z)))
    (fun s => vCutOp true (lawV d m (V.const (IU882.C M)) u s v) (h.code t s v))

theorem forecast_process (ad : AD M) (h : ChildPay l m R₁) : Process M (forecast d l m R₁) :=
  ⟨fun i y => chargeV d h i (cylD y (startV l m i)) (observationV _ _ y),
    fun k => along_unit d (J:=charge d m R₁ k) (fun i y => chargeV d h (Num.const _) i y) _
      (fun _ e => charge_unit d ad h e)⟩

theorem paid_adapted (h : ChildPay l m R₁) : nextAdapted d l m (paid d l m R₁) := by
  intro x
  refine ⟨fun i => R₁ i (Cyl x (start l m (S i))),
    ⟨fun i y => h.code i (cylD (RV.const _) (startV l m i.s)) y,
      fun i => h.unit i _ ⟨x,rfl⟩⟩,?_⟩
  intro i z e; rw [paid,alongHistory,e]

theorem forecast_adapted (ad : AD M) (h : ChildPay l m R₁) :
    nextAdapted d l m (forecast d l m R₁) := by
  intro x
  refine ⟨fun i => charge d m R₁ i (Cyl x (start l m i)),
    ⟨fun i y => chargeV d h i (cylD (RV.const _) (startV l m i)) y,
      fun i => charge_unit d ad h ⟨x,rfl⟩⟩,?_⟩
  intro i z e
  rw [start_step] at e
  rw [forecast,alongHistory,lower_cell (leP _ _) e]

def childArea (m : Nat) (a : N M) (Y : N M → Real M → M.obj) (z : Real M) :=
  treeSum m a (fun c => CutMul M (prefixWeight d c z) (Y c z))

theorem child_area_unit (ad : AD M) {Y : N M → Real M → M.obj} (e : Level k a)
    (t : ∀ c, belowWord m a c → UnitRail M (Y c)) : UnitRail M (childArea d m a Y) := by
  have p (c) := prefix_unit d ad c
  refine ⟨tree_rails (J:=fun c z => CutMul M (prefixWeight d c z) (Y c z))
    (fun c b => ((p c).mul (t c b)).r),fun z => ?_⟩
  have v := (p a).b z
  rw [← Block.prefix_sum d ad e m z] at v
  exact subChain (tree_mono (fun c b => ((p c).mul (t c b)).r.cut z)
    (fun c _ => (p c).r.cut z) (fun c b => weakMul ((p c).r.cut z) ((t c b).r.cut z) ((t c b).b z))) v

theorem integrate_children (ad : AD M) {Y : N M → Real M → M.obj} (e : Level k a)
    (t : ∀ c, belowWord m a c → UnitRail M (Y c)) (v : M.mem E (ActualBorel M))
    (p : UnitRail M (alongHistory d Y (k +ₘ width M m))) :
    railIntegral (childArea d m a Y) (observedMass d) E =
      railIntegral (alongHistory d Y (k +ₘ width M m)) d.μ (historyEvent d a E) := by
  induction m generalizing k a with
  | zero =>
    rw [width,p0] at p ⊢
    exact (path_transport d ad (J:=Y) (t a rfl) p e v).symm
  | succ m ih =>
    have y := IU821FO.child e (Or.inl (rfl : (0:N M) = 0))
    have z := IU821FO.child e (Or.inr (rfl : (1:N M) = 1))
    have b (c) (h : belowWord m (extend a 0) c) := t c (.inl h)
    have c (j) (h : belowWord m (extend a 1) j) := t j (.inr h)
    rw [depth_s] at p ⊢
    rw [rail_add (child_area_unit d ad y b) (child_area_unit d ad z c)
      (child_area_unit d ad e t) (observed_finite d) v (fun _ => rfl),ih y b p,ih z c p]
    exact (additive_marked_fork (rail_finite p (fair_law d.m)) (pull_borel d.e v) e).symm
end IU881.Freeze.Block.Fourier
