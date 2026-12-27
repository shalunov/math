import IU881Realized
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

theorem short_mesh (M : Model.{u}) :
    4 * density (width M 2) = 1 ∧ 16 * density (width M 4) = 1 ∧
    32 * density (width M 5) = 1 := by
  have z := @density_inverse M 0
  rw [period,pow_zero,ord_one, _root_.one_mul] at z
  have a := density_half (0 : N M)
  have b := density_half (width M 1)
  have c := density_half (width M 2)
  have f := density_half (width M 3)
  have e := density_half (width M 4)
  simp only [width] at *
  grind only

theorem pair_mesh (M : Model.{u}) :
    density (width M 4) = density (width M 2) * density (width M 2) := by
  obtain ⟨u,v,_⟩ := short_mesh M
  have p := congrArg (fun t => t*t) u
  grind only

theorem value_mesh (k : N M) : cutVal M (mesh k) = density k :=
  congrArg embed (asNN_v (rat (dyQ k 0)))

theorem price_product (ad : AD M) (e : Level k a) (v : belowWord m a c) (z : Real M) :
    cutVal M (prefixWeight d a z) * probs d m a z c = cutVal M (prefixWeight d c z) := by
  rw [probs,← cv_mul (ev_unit (prefix_unit d ad a) z) (ev_unit (raw_unit d ad e v) z),
    raw_product d ad e v z]

theorem two_product (ad : AD M) (e : Level k a)
    (h : belowWord 2 a b) (j : belowWord 2 b c) (r : belowWord 4 a c) (z : Real M) :
    probs d 4 a z c = probs d 2 a z b * probs d 2 b z c := by
  have g := leaf_level e h
  by_cases p : prefixWeight d a z = M.empty
  · obtain ⟨q,t⟩ := raw_zero d ad e h p
    simp only [probs,t,(raw_zero d ad g j q).2,(raw_zero d ad e r p).2,value_mesh,pair_mesh]
  have u : cutVal M (prefixWeight d a z) ≠ 0 := by
    intro w
    apply p
    rw [← cv_raw (ev_unit (prefix_unit d ad a) z),w]
    rfl
  apply mul_left_cancel₀ u
  rw [price_product d ad e r,← mul_assoc,price_product d ad e h,price_product d ad g j]

theorem pair_start (n : N M) :
    start (0:N M) 4 n = start 0 2 (ev n) ∧
    start (width M 2) 4 n = start 0 2 (S (ev n)) := by
  constructor <;> apply ord_inj <;> simp only [start,lineSlot,ev,ord_add,ord_mul,width,ord_succ,ord_zero] <;>
    grind only

theorem corresponding (ad : AD M) (h : start l 4 n = start (0:N M) 2 k) (x : Real M) :
    realized d l 4 x n = realized d 0 2 x k * realized d 0 2 x (S k) := by
  have q : start l 4 (S n) = start (0:N M) 2 (S (S k)) := by
    rw [start_step,h,start_step,start_step]; simp only [width,ps,p0]
  have r := actual_child l 4 n x
  rw [h,q] at r
  unfold realized rowQ
  rw [h,q]
  exact two_product d ad (k:=start (0:N M) 2 k) ⟨x,rfl⟩ (actual_child 0 2 k x)
    (actual_child 0 2 (S k) x) r _
end IU881.Freeze.Block.Fourier
