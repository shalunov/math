import IU881ChildPay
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

theorem charge_area (ad : AD M) (h : ChildPay l m R₁) (e : Level (start l m n) a) (z : Real M) :
    CutMul M (prefixWeight d a z) (charge d m R₁ n a z) = childArea d m a (R₁ n) z := by
  have t : typedOn m a (fun c => CutMul M (raw d m a c z) (R₁ n c z)) :=
    fun _ v => cutMul_mem ((raw_unit d ad e v).r.cut _) ((h.child e v).r.cut _)
  rw [charge,← tree_scale t ((prefix_unit d ad a).r.cut z)]
  apply tree_congr
  intro c v
  rw [← cut_mul_assoc ((prefix_unit d ad a).r.cut z) ((raw_unit d ad e v).r.cut _)
    ((h.child e v).r.cut _),raw_product d ad e v]

theorem child_test (ad : AD M) (h : ChildPay l m R₁) :
    tested d l m (paid d l m R₁) (forecast d l m R₁) := by
  intro n a e E b
  have g := (paid_process d h).unit n
  unfold paid at g ⊢
  unfold forecast
  rw [start_step] at g ⊢
  rw [← integrate_children d ad e (fun _ => h.child e) b g,
    path_transport d ad (J:=charge d m R₁ n) (charge_unit d ad h e)
      ((forecast_process d ad h).unit n) e b]
  exact congrArg (fun P => railIntegral P (observedMass d) E)
    (funext (fun z => (charge_area d ad h e z).symm))

def sumsOn (d : HistoryData M) (Z : N M → Real M → M.obj) :=
  conullAt d (fun x => CutSummable M (fun i => Z i x))

theorem predictable_iff (ad : AD M) (h : ChildPay l m R₁) (g : 0 < width M m) :
    sumsOn d (paid d l m R₁) ↔ sumsOn d (forecast d l m R₁) := by
  have p := paid_process d h
  have q := forecast_process d ad h
  have t := child_test d ad h
  have r : tested d l m (forecast d l m R₁) (paid d l m R₁) :=
    fun i a b E y => (t i a b E y).symm
  exact ⟨transferred_series d p q (stop_transfer d p q (paid_adapted d h) g t),
    transferred_series d q p (stop_transfer d q p (forecast_adapted d ad h) g r)⟩

variable {S₁ : N M → M.obj}

theorem realSequence.code (t : realSequence M S₁) (v : Num A i) : V A (fun x => S₁ (i x)) := by
  have w : (fun x => S₁ (i x)) = fun x => IU823FO.read M (wordGraph M S₁) (i x).v :=
    funext fun x => (t.1.2 _).symm
  rw [w]
  exact (V.const _).rd v.v

theorem realSequence.unit (t : realSequence M S₁) (n : N M) : inUnit M (S₁ n) := by
  have a := t.1.1.2 _ n.ok
  rw [t.1.2] at a
  exact ⟨a,t.2.1 _⟩

def childResidual (l : N M) (m : Nat) (T : N M → M.obj) (v n c : N M) (z : Real M) :=
  squareChange M (raw d m (Cyl (unword c) (start l m n)) (neighbor l m v n (unword c)) z) (T n)

theorem child_residual (ad : AD M) (l : N M) (m : Nat) (t : realSequence M S₁) (v : N M) :
    ChildPay l m (childResidual d l m S₁ v) := by
  refine ⟨fun i j y => square_change_V (lawV d m (V.const (IU882.C M))
    (cylD (IU821FO.unwordD j) (startV _ _ i)) (neighborV _ _ (Num.const _) i (IU821FO.unwordD j)) y)
    (t.code i),fun n c _ => ?_⟩
  have b : UnitRail M (fun _ => S₁ n) := ⟨fixedRails (t.unit n).1,fun _ => (t.unit n).2⟩
  exact (raw_unit d ad (k:=start l m n) ⟨unword c,rfl⟩ (neighbor_child l m v n (unword c))).change b

theorem child_residual_read (l : N M) (m : Nat) (S₁ : N M → M.obj) (v n : N M) (x : Real M) :
    paid d l m (childResidual d l m S₁ v) n x =
      squareChange M (taggedPrice d l m v n x) (S₁ n) := by
  have t := agreeCyl (unword_cyl (Cyl x (start l m (S n))))
  have j : start l m n ≤ start l m (S n) := by rw [start_step]; exact leP _ _
  have q := lower_cell j (cyl_eq t)
  rw [paid,alongHistory,childResidual,taggedPrice,← q,← neighbor_congr l m v n t]

def drift (l : N M) (m : Nat) (T : N M → M.obj) (v : N M) :=
  forecast d l m (childResidual d l m T v)

theorem drift_summable (ad : AD M) (t : realSequence M S₁) (p : conullAt d (straightAt d β m S₁))
    (w : 0 < width M m) (g : star (width M m) v) :
    sumsOn d (drift d (width M β) m S₁ v) := by
  apply (predictable_iff d ad (child_residual d ad _ _ t v) w).mp
  obtain ⟨U,e,h⟩ := p
  refine ⟨U,e,fun x q => ?_⟩
  simp only [child_residual_read]; exact (h x q).1 v g
end IU881.Freeze.Block.Fourier
