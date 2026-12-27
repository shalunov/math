import IU881BinaryTensor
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

def interval (r : SR M) := 0 ≤ r ∧ r ≤ 1
def narrow (r : SR M) := 0 ≤ r ∧ r + r ≤ 1
def chord (r : SR M) := rad (1-r*r)
def distSq (x y : SR M) := (x-y)*(x-y)
def affinity (x y : SR M) := x*y + chord x * chord y

theorem narrow_mul (b : narrow δ) (u : interval r₁) : narrow (δ*r₁) := by
  have h := mul_nonneg b.1 u.1
  have g := mul_le_mul_of_nonneg_left u.2 b.1
  unfold narrow at *; grind only

theorem narrow_interval (b : narrow δ) : interval δ := by
  unfold narrow at b; unfold interval; grind only

theorem chord_value (h : narrow r₁) :
    chord r₁ * chord r₁ = 1 - r₁*r₁ ∧ interval (chord r₁) ∧ 1 ≤ chord r₁ + chord r₁ := by
  have f := mul_nonneg (show 0 ≤ 1 - r₁ - r₁ by unfold narrow at h; grind only) h.1
  have g := mul_self_nonneg r₁
  obtain ⟨_,u⟩ := h
  have a : chord r₁ * chord r₁ = 1 - r₁*r₁ := rad_square (by grind only)
  have z := rad_nonneg (1-r₁*r₁)
  change 0 ≤ chord r₁ at z
  have p := mul_self_nonneg (1 - chord r₁)
  have q : chord r₁ ≤ 1 := by grind only
  have b := mul_le_mul_of_nonneg_left q z
  exact ⟨a,⟨z,q⟩,by grind only⟩

theorem chord_lip (p : narrow r₁) (q : narrow r₂) :
    distSq (chord r₁) (chord r₂) ≤ distSq r₁ r₂ := by
  obtain ⟨a,b,c⟩ := chord_value p
  obtain ⟨w,x,y⟩ := chord_value q
  have h : 1 ≤ chord r₁ + chord r₂ := by grind only
  have u : r₁ + r₂ ≤ 1 := by unfold narrow at p q; grind only
  have t := add_nonneg p.1 q.1
  have f := mul_le_mul_of_nonneg_right u t
  have g := mul_le_mul_of_nonneg_right h (add_nonneg b.1 x.1)
  have e : (chord r₁-chord r₂)*(chord r₁+chord r₂) = (r₂-r₁)*(r₁+r₂) := by grind only
  have l := mul_le_mul_of_nonneg_left (show 1 ≤ (chord r₁+chord r₂)*(chord r₁+chord r₂) by grind only)
    (mul_self_nonneg (chord r₁-chord r₂))
  have k := mul_le_mul_of_nonneg_left (show (r₁+r₂)*(r₁+r₂) ≤ 1 by grind only) (mul_self_nonneg (r₁-r₂))
  have i := congrArg (fun x => x*x) e
  unfold distSq; grind only

theorem affinity_bound (p : narrow r₁) (q : narrow r₂) :
    interval (affinity r₁ r₂) ∧ distSq r₁ r₂ ≤ 2*(1-affinity r₁ r₂) ∧
      2*(1-affinity r₁ r₂) ≤ 2 * distSq r₁ r₂ := by
  have a := (chord_value p).1
  have b := (chord_value q).1
  have u := mul_self_nonneg (r₁-r₂)
  have v := mul_self_nonneg (chord r₁-chord r₂)
  have z := chord_lip p q
  have w := add_nonneg (mul_nonneg p.1 q.1)
    (mul_nonneg (chord_value p).2.1.1 (chord_value q).2.1.1)
  unfold affinity interval; unfold distSq at *; grind only

theorem aff_scaled (b : narrow δ) (x : interval r₁) (y : interval r₂) :
    interval (affinity (δ*r₁) (δ*r₂)) ∧
    δ*δ*distSq r₁ r₂ ≤ 2*(1-affinity (δ*r₁) (δ*r₂)) ∧
    1-affinity (δ*r₁) (δ*r₂) ≤ δ*δ*distSq r₁ r₂ := by
  obtain ⟨a,p,q⟩ := affinity_bound (narrow_mul b x) (narrow_mul b y)
  exact ⟨a,by unfold distSq at *; grind only⟩

def boundedSeq (J : N M → SR M) := RC J ∧ ∀ n, interval (J n)
def ray (δ : SR M) (J : N M → SR M) (i : N M) := δ * J i
def arc (δ : SR M) (J : N M → SR M) (i : N M) := chord (ray δ J i)
def feature (δ : SR M) (J : N M → SR M) := tensor (ray δ J) (arc δ J)
def affinities (δ : SR M) (J K : N M → SR M) :=
  pairFactor (ray δ J) (arc δ J) (ray δ K) (arc δ K)
def affinityProduct (δ : SR M) (J K : N M → SR M) (n : N M) := product n (affinities δ J K)

theorem SV.chordOf {s : Γ → SR M} (h : SV A s) : SV A (fun t => chord (s t)) :=
  ((SV.const _).sub (h.mul h)).rad
theorem RC.rayOf (h : RC J) (δ : SR M) : RC (ray δ J) := (RC.const _).mul h
theorem RC.arcOf (h : RC J) (δ : SR M) : RC (arc δ J) := fun _ _ _ t => (h.rayOf δ t).chordOf
theorem RC.feat (h : RC J) (δ : SR M) (n : N M) : RC (feature δ J n) :=
  tensor_code (h.rayOf δ) (h.arcOf δ) n
theorem RC.aff (h : RC J) (g : RC K) (δ : SR M) : RC (affinities δ J K) :=
  ((h.rayOf δ).mul (g.rayOf δ)).add ((h.arcOf δ).mul (g.arcOf δ))

theorem feature_dot (h : RC J) (g : RC K) (δ : SR M) (n : N M) :
    dot (pow n) (feature δ J n) (feature δ K n) = affinityProduct δ J K n :=
  dot_tensor (h.rayOf δ) (h.arcOf δ) (g.rayOf δ) (g.arcOf δ) n

theorem interval_product (h : interval r₁) (g : interval r₂) : interval (r₁*r₂) :=
  ⟨mul_nonneg h.1 g.1,by have := mul_le_mul_of_nonneg_left g.2 h.1; unfold interval at h; grind only⟩

theorem product_bound (h : boundedSeq J) (n : N M) : interval (product n J) := by
  apply D.ind (r:=fun i => interval (product i J)) _ _ _ n
  · let t := h.1.productV (Num.norm (V.root M))
    exact ((SV.const _).le t).and (t.le (SV.const _))
  · rw [product_zero]; exact ⟨zero_le_one,le_rfl⟩
  intro i ih
  rw [product_step h.1]
  exact interval_product ih (h.2 i)

theorem feature_bound (p : narrow δ) (h : boundedSeq J) (n : N M) : boundedSeq (feature δ J n) := by
  refine ⟨h.1.feat _ _,fun a => product_bound ⟨factor_code (h.1.rayOf δ) (h.1.arcOf δ) a,?_⟩ n⟩
  intro i
  have u := narrow_mul p (h.2 i)
  unfold factor; split
  · exact narrow_interval u
  exact (chord_value u).2.1
end IU881.Freeze.Block.Fourier
