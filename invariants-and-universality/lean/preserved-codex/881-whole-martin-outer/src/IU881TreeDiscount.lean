import IU881TreeCauchy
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

def digitDepth (i : N M) := start 0 2 i
def digit (x : Real M) (i : N M) := Cyl x (digitDepth i)

theorem digitV (v : RV A y) (t : Num A i) : Num A (fun a => digit (y a) (i a)) :=
  cylD v (startV 0 2 t)

theorem digitDepth_step (i : N M) : digitDepth (S i) = S (S (digitDepth i)) := by
  rw [digitDepth,start_step]; simp only [width,ps,p0,digitDepth]

theorem digit_mono (u : a ≤ b) : digitDepth a ≤ digitDepth b :=
  monoR _ (ord_le.mp (by rw [ord_mul,ord_mul]; exact mul_le_mul_of_nonneg_left (ord_mono u) (ord_nonneg _)))

theorem digit_prefix (e : digit x a = digit z a) (u : b ≤ a) : digit x b = digit z b :=
  lower_cell (digit_mono u) e

theorem digit_density (i : N M) : 4 * density (digitDepth (S i)) = density (digitDepth i) := by
  rw [digitDepth_step]
  have a := density_half (S (digitDepth i))
  have b := density_half (digitDepth i)
  grind only

def quadratic (z x : Real M) (i : N M) := childVariance 2 (digit x i) (probs d 2 (digit x i) z)

theorem quadraticV (z : Real M) (p : RV A y) (u : Num A i) :
    SV A (fun a => quadratic d z (y a) (i a)) :=
  branch_code (j':=fun a c => distSq (probs d 2 (digit (y a) (i a)) z c) (density (width M 2)))
    2 (digitV p u) (fun j => (cutValV (lawV d 2 (V.const (IU882.C M)) (digitV p u) j
      (RV.const z))).squared (SV.const _))

theorem quadraticC (z x : Real M) : RC (quadratic d z x) :=
  fun _ _ _ i => quadraticV d z (RV.const x) i

def running (z x : Real M) (i : N M) := fold i (quadratic d z x)

theorem runningV (z : Real M) (p : RV A y) (u : Num A i) :
    SV A (fun a => running d z (y a) (i a)) :=
  foldV (H:=fun a => quadratic d z (y a)) u (quadraticV d z p.up (Num.norm (V.last A)))

theorem running_local (z : Real M) (e : digit x n = digit p n) (u : k ≤ n) :
    running d z x k = running d z p k := by
  apply fold_congr (quadraticC d _ _) (quadraticC d _ _)
  intro j t
  unfold quadratic
  rw [digit_prefix e (ll (le_of_lt t) u)]

def room (z : Real M) (k : N M) (x : Real M) (n : N M) :=
  2 - 8 * (running d z x n - running d z x k)

theorem roomV (z : Real M) (k : N M) (v : RV A y) (h : Num A i) :
    SV A (fun a => room d z k (y a) (i a)) :=
  (SV.const 2).sub ((SV.const 8).mul ((runningV d z v h).sub (runningV d z v (Num.const k))))

theorem room_next (z x : Real M) (k n : N M) :
    room d z k x (S n) = room d z k x n - 8*quadratic d z x n := by
  unfold room running
  rw [fold_succ (quadraticC d z x)]; grind only

theorem room_local (z : Real M) (e : digit x n = digit p n) (u : k ≤ n) :
    room d z k x (S n) = room d z k p (S n) := by
  rw [room_next,room_next]
  unfold room quadratic
  rw [running_local d z e (refl _),running_local d z e u,e]

theorem room_le (z x : Real M) (g : k ≤ n) : room d z k x n ≤ 2 := by
  have e := fold_inc (quadraticC d z x) (fun _ => childVariance_nonneg _ _ _) g
  unfold room running; grind only

theorem room_discount (ad : AD M) (z x : Real M) (g : k ≤ n) :
    4 * room d z k x (S n) *
      branch 2 (digit x n) (fun c => probs d 2 (digit x n) z c * probs d 2 (digit x n) z c) ≤
        room d z k x n := by
  have u : simplex 2 (digit x n) (probs d 2 (digit x n) z) := probs_simplex d ad (k:=digitDepth n) ⟨x,rfl⟩ 2 z
  rw [variance_formula u]
  change 4 * room d z k x (S n) * (density (width M 2) + quadratic d z x n) ≤ _
  have q : 0 ≤ quadratic d z x n := childVariance_nonneg _ _ _
  have b := mul_le_mul_of_nonneg_right (room_le d z x (ll g (le_of_lt (next n)))) q
  have r := room_next d z x k n
  have f := congrArg (fun s => room d z k x (S n) * s) (short_mesh M).1
  grind only
end IU881.Freeze.Block.Fourier
