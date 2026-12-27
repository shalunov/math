import IU881WaveQuadrants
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

def numeralNN (i : N M) : NN M := ⟨_,grid_mem 0 i,by
  rcases casesN i with rfl|⟨j,rfl⟩
  · rw [grid_zero]; exact ⟨qOne M,subNil _⟩
  rw [grid_next]; exact ⟨_,subId _⟩⟩

def ordVal (i : N M) := embed (numeralNN i)
theorem ordV (u : Num A i) : SV A (fun t => ordVal (i t)) :=
  (gridV (Num.const _) u).ord (V.const _)
theorem ord_zero (M : Model.{u}) : ordVal (0 : N M) = 0 :=
  congrArg embed (NN.ext (grid_zero 0))

theorem ord_succ (i : N M) : ordVal (S i) = ordVal i + 1 := by
  change embed _ = embed _ + embed 1
  rw [← embed_add]
  apply congrArg embed; apply NN.ext
  change gridCut 0 (S i) = CutAdd M (gridCut 0 i) (CutOne M)
  have h : mesh (0 : N M) = CutOne M := by
    have t := grid_top (0 : N M)
    rw [pow_zero] at t
    exact (grid_next 0 0).symm.trans t
  rw [grid_step,h]

theorem ord_one (M : Model.{u}) : ordVal (1 : N M) = 1 := by
  change ordVal (S (0 : N M)) = _
  rw [ord_succ,ord_zero]; grind only

theorem ord_add (a b : N M) : ordVal (a +ₘ b) = ordVal a + ordVal b := by
  apply D.ind (r:=fun i => ordVal (a +ₘ i) = ordVal a + ordVal i) _ _ _ b
  · let i := Num.norm (V.root M)
    exact (ordV ((Num.const _).add i)).eq ((SV.const _).add (ordV i))
  · rw [p0,ord_zero]; grind only
  intro i ih
  rw [ps,ord_succ,ih,ord_succ]; grind only

theorem ord_mul (a b : N M) : ordVal (a *ₘ b) = ordVal a * ordVal b := by
  apply D.ind (r:=fun i => ordVal (a *ₘ i) = ordVal a * ordVal i) _ _ _ b
  · let i := Num.norm (V.root M)
    exact (ordV (numTimes (Num.const _) i)).eq ((SV.const _).mul (ordV i))
  · rw [IU862.Native.Arithmetic.mul_zero,ord_zero]; grind only
  intro i ih
  rw [mul_succ,ord_add,ih,ord_succ]; grind only

theorem ord_nonneg (a : N M) : 0 ≤ ordVal a := embed_nonneg _

theorem ord_mono {a b : N M} (e : a ≤ b) : ordVal a ≤ ordVal b := by
  obtain ⟨c,rfl⟩ := decompose_le e
  rw [ord_add]; have := ord_nonneg c; grind only
theorem ord_strict {a b : N M} (e : a < b) : ordVal a < ordVal b := by
  have t := ord_mono (Sle.mpr e)
  rw [ord_succ] at t; grind only
theorem ord_le {a b : N M} : ordVal a ≤ ordVal b ↔ a ≤ b :=
  ⟨fun e => (total a b).resolve_right (fun h => not_lt.mpr e (ord_strict h)),ord_mono⟩
theorem ord_lt {a b : N M} : ordVal a < ordVal b ↔ a < b :=
  ⟨fun e => (split_lt a b).resolve_right (fun h => not_le.mpr e (ord_mono h)),ord_strict⟩
theorem ord_inj {a b : N M} (e : ordVal a = ordVal b) : a=b :=
  anti (ord_le.mp e.le) (ord_le.mp e.ge)

def period (k : N M) := ordVal (pow k)
theorem period_pos (k : N M) : 0 < period k := by
  have h := ord_strict (pow_pos k)
  rwa [ord_zero] at h
theorem period_next (k : N M) : period (S k) = 2 * period k := by
  unfold period; rw [pow_next,ord_add]; grind only

theorem dyadicValV (u : Num A i) : SV A (fun t => period (i t)) := ordV (dyadicV u)
end IU881.Freeze.Block.Fourier
