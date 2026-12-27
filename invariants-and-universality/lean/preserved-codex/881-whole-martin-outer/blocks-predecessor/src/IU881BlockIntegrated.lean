import IU881BlockRails
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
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

theorem integrate_area (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M)
    (h : Level k a) (m : Nat) (u : M.mem E (ActualBorel M)) :
    railIntegral (area d X j m a) (observedMass d) E =
      railIntegral (alongHistory d (second d X j) (plus k (width M m))) d.μ (historyEvent d a E) := by
  induction m generalizing k a with
  | zero =>
    rw [width,p0]
    exact (path_transport d ad (J:=second d X j) (second_unit d ad e j a)
      (along_second d ad e j k) h u).symm
  | succ m ih =>
    have l := child h (Or.inl (rfl : (0:N M) = 0))
    have r := child h (Or.inr (rfl : (1:N M) = 1))
    have g := rail_finite (along_second d ad e j (plus (S k) (width M m))) (fair_law d.m)
    rw [rail_add (area_unit d ad e j l m) (area_unit d ad e j r m)
      (area_unit d ad e j h (m+1)) (observed_finite d) u (fun _ => rfl),
      ih l,ih r,depth_s]
    exact (additive_marked_fork g (pull_borel d.e u) h).symm

theorem step_on_history (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M)
    (h : Level k a) (m : Nat) (u : M.mem E (ActualBorel M)) :
    CutAdd M (railIntegral (alongHistory d (energy d X j m) k) d.μ (historyEvent d a E))
      (railIntegral (alongHistory d (second d X j) k) d.μ (historyEvent d a E)) =
    railIntegral (alongHistory d (second d X j) (plus k (width M m))) d.μ (historyEvent d a E) := by
  rw [← integrate_area d ad e j h m u,
    path_transport d ad (J:=energy d X j m) (energy_unit d ad e j h m) (along_energy d ad e j m k) h u,
    path_transport d ad (J:=second d X j) (second_unit d ad e j a) (along_second d ad e j k) h u]
  exact (rail_add ((prefix_unit d ad a).mul (energy_unit d ad e j h m))
    ((prefix_unit d ad a).mul (second_unit d ad e j a))
    (area_unit d ad e j h m) (observed_finite d) u (area_decompose d ad e j h m)).symm

theorem step_on_names (ad : AD M) (e : M.mem X (ActualBorel M)) (j k : N M)
    (m : Nat) (u : M.mem E (ActualBorel M)) :
    CutAdd M (railIntegral (alongHistory d (energy d X j m) k) d.μ (obsPull M d.G d.B E))
      (railIntegral (alongHistory d (second d X j) k) d.μ (obsPull M d.G d.B E)) =
    railIntegral (alongHistory d (second d X j) (plus k (width M m))) d.μ (obsPull M d.G d.B E) := by
  have s := rail_finite (along_energy d ad e j m k) (fair_law d.m)
  have v (i) := rail_finite (along_second d ad e j i) (fair_law d.m)
  exact assemble_level (finite_pair s (v k)) (v _) (pull_borel d.e u) k
    (fun _ h => step_on_history d ad e j h m u)

def start (l : N M) (m : Nat) (i : N M) := lineSlot l (width M m) i

theorem startV (l : N M) (m : Nat) (h : Num A i) :
    Num A (fun t => start l m (i t)) := lineSlotV _ _ h

theorem start_step (l : N M) (m : Nat) (i : N M) :
    start l m (S i) = plus (start l m i) (width M m) := by
  unfold start lineSlot
  rw [mul_succ]
  exact (IU821FO.add_assoc _ _ _).symm

def charged (X : M.obj) (j l : N M) (m : Nat) (i : N M) :=
  alongHistory d (energy d X j m) (start l m i)

def squared (X : M.obj) (j l : N M) (m : Nat) (i : N M) :=
  alongHistory d (second d X j) (start l m i)

theorem chargedV (m : Nat) (l : N M) (e : V A f) {h : Γ → N M} (j : Num A h) (u : Num A i)
    (v : RV A y) : V A (fun t => charged d (f t) (h t) l m (i t) (y t)) :=
  energyV d m e j (cylD v (startV l m u)) (observationV _ _ v)

theorem charged_code (X : M.obj) (j l : N M) (m : Nat) : RailBank M (charged d X j l m) :=
  fun i v => chargedV d m l (V.const _) (Num.const _) i v

theorem squared_code (X : M.obj) (j l : N M) (m : Nat) : RailBank M (squared d X j l m) :=
  fun i v => secondV d (V.const _) (Num.const _) (cylD v (startV l m i)) (observationV _ _ v)

end IU881.Freeze.Block
